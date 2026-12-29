import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
namespace HtLength

/-- Integrating coverage on a bounded strip gives a lower bound m log T
on the expected length. Choose T above the putative finite width. -/
theorem infinite {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (m : ℝ) (hm : 0 < m)
    (hl : Measurable l) (hu : Measurable u)
    (h : ∀ t : ℝ, 1 < t → m/t ≤ μ.real {ω | l ω ≤ t ∧ t ≤ u ω}) :
    ¬ Integrable (fun ω => max (u ω - l ω) 0) μ := by
  intro hi
  let L : ℝ := ∫ ω, max (u ω - l ω) 0 ∂μ
  have hn : 0 ≤ L := integral_nonneg (fun _ => le_max_right _ _)
  let T := Real.exp (L/m + 1)
  have ht : 1 ≤ T := Real.one_le_exp_iff.mpr (add_nonneg (div_nonneg hn hm.le) zero_le_one)
  let ν : Measure ℝ := volume.restrict (Ioc 1 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let E : Set (ℝ × Ω) := {p | l p.2 ≤ p.1 ∧ p.1 ≤ u p.2}
  have he : MeasurableSet E :=
    (measurableSet_le (hl.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (hu.comp measurable_snd))
  let f : ℝ → Ω → ℝ := fun t ω => E.indicator 1 (t, ω)
  have hf : Integrable (Function.uncurry f) (ν.prod μ) :=
    (integrable_const (1 : ℝ)).indicator he
  have ha (t : ℝ) (ht' : 1 < t) : m*t⁻¹ ≤ ∫ ω, f t ω ∂μ := by
    change m*t⁻¹ ≤ ∫ ω, ({w | l w ≤ t ∧ t ≤ u w} : Set Ω).indicator 1 ω ∂μ
    have hw : MeasurableSet {w | l w ≤ t ∧ t ≤ u w} :=
      (measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const hu)
    rw [integral_indicator_one hw, ← div_eq_mul_inv]
    exact h t ht'
  have hb (ω : Ω) : (∫ t, f t ω ∂ν) ≤ max (u ω - l ω) 0 := by
    change (∫ t, (Icc (l ω) (u ω)).indicator 1 t ∂ν) ≤ _
    rw [integral_indicator_one measurableSet_Icc, ← Real.volume_real_Icc]
    dsimp [ν]
    rw [measureReal_def, Measure.restrict_apply measurableSet_Icc]
    exact measureReal_mono inter_subset_left measure_Icc_lt_top.ne
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Icc 1 T) :=
    continuousOn_id.inv₀ (fun _ ht' => (zero_lt_one.trans_le ht'.1).ne')
  have hint : Integrable (fun t : ℝ => t⁻¹) ν :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hbound : m * Real.log T ≤ L := by
    calc
      _ = ∫ t, m * t⁻¹ ∂ν := by
        rw [integral_const_mul]
        have hi' := integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le ht)
        rw [intervalIntegral.integral_of_le ht, div_one] at hi'
        exact congrArg (fun x => m*x) hi'.symm
      _ ≤ ∫ t, ∫ ω, f t ω ∂μ ∂ν := by
        refine integral_mono_ae (hint.const_mul m) hf.integral_prod_left ?_
        exact (ae_restrict_mem measurableSet_Ioc).mono (fun t ht' => ha t ht'.1)
      _ = ∫ ω, ∫ t, f t ω ∂ν ∂μ := integral_integral_swap hf
      _ ≤ L := integral_mono hf.integral_prod_right hi hb
  dsimp [T] at hbound
  rw [Real.log_exp, mul_add, mul_div_cancel₀ _ hm.ne', mul_one] at hbound
  exact (not_le_of_lt (lt_add_of_pos_right _ hm)) hbound

end HtLength
