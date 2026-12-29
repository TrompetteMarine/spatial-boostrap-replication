import FieldBridge
import Domination

/-! A supplementary consequence for the two-site example, separate from I013. -/
open MeasureTheory Set TailBridge
namespace StressBridge

/-- In site coordinates the sum and contrast vary while the reading is fixed. -/
theorem curve (a w R : ℝ) (ha : a ≤ 1/4) (hw : 0 ≤ w) (hR : w ≤ R) :
    let x := Real.sqrt (w/2) + Real.sqrt ((1/2-a)*(R-w))
    let y := Real.sqrt (w/2) - Real.sqrt ((1/2-a)*(R-w))
    (x+y)^2/2 = w ∧ Domination.twoQ a x y = (1/2-a)*R := by
  dsimp only [Domination.twoQ]
  have h := Real.sq_sqrt (show 0 ≤ w/2 by positivity)
  have hc := Real.sq_sqrt (mul_nonneg (show 0 ≤ 1/2 - a by linarith) (sub_nonneg.mpr hR))
  constructor
  · linarith
  · linear_combination (1-2*a)*h + hc

/-- The nonnegative upper and symmetric relative-error endpoints contain zero
whenever the population target is zero. At a zero target no ratio is used. -/
theorem zeroCase (p B S r A q α : ℝ) (j : ℕ)
    (hp : 1 < p) (hB : 1 < B) (hS : 0 ≤ S) (_hr : 0 ≤ r) (_hr' : r < 1)
    (ha : 0 < α) (hq : q^j < α) (hA : A = 0) :
    0 ≤ p/(p-1)*S/(B*(1-q^j/α)) ∧
    (∀ v : ℝ, 0 < v → 0 ≤ p/(p-1)*S/(B*v)) ∧
    A/(1+r) = 0 ∧ A/(1-r) = 0 := by
  have hd : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  have hb : 0 < B := by linarith
  have hn := sub_pos.mpr ((div_lt_one ha).mpr hq)
  exact ⟨div_nonneg (mul_nonneg hd.le hS) (mul_pos hb hn).le,
    fun v hv => div_nonneg (mul_nonneg hd.le hS) (mul_pos hb hv).le,
    by simp [hA], by simp [hA]⟩

theorem bounded {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (m T : ℝ) (ht : 1 ≤ T)
    (hl : Measurable l) (hu : Measurable u)
    (h : ∀ t : ℝ, 1 < t → t ≤ T → m/t ≤ μ.real {ω | l ω ≤ t ∧ t ≤ u ω}) :
    Integrable (fun ω => max (u ω - l ω) 0) μ →
    m * Real.log T ≤ ∫ ω, max (u ω - l ω) 0 ∂μ := by
  intro hi
  let L : ℝ := ∫ ω, max (u ω - l ω) 0 ∂μ
  let ν : Measure ℝ := volume.restrict (Ioc 1 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let E : Set (ℝ × Ω) := {p | l p.2 ≤ p.1 ∧ p.1 ≤ u p.2}
  have he : MeasurableSet E :=
    (measurableSet_le (hl.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (hu.comp measurable_snd))
  let f : ℝ → Ω → ℝ := fun t ω => E.indicator 1 (t, ω)
  have hf : Integrable (Function.uncurry f) (ν.prod μ) :=
    (integrable_const (1 : ℝ)).indicator he
  have ha (t : ℝ) (ht' : 1 < t) (htt : t ≤ T) : m*t⁻¹ ≤ ∫ ω, f t ω ∂μ := by
    change m*t⁻¹ ≤ ∫ ω, ({w | l w ≤ t ∧ t ≤ u w} : Set Ω).indicator 1 ω ∂μ
    have hw : MeasurableSet {w | l w ≤ t ∧ t ≤ u w} :=
      (measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const hu)
    rw [integral_indicator_one hw, ← div_eq_mul_inv]
    exact h t ht' htt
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
        exact (ae_restrict_mem measurableSet_Ioc).mono (fun t ht' => ha t ht'.1 ht'.2)
      _ = ∫ ω, ∫ t, f t ω ∂ν ∂μ := integral_integral_swap hf
      _ ≤ L := integral_mono hf.integral_prod_right hi hb
  exact hbound

/-- Lower bound with the actual rare draws, for any reported endpoints
depending on audited totals and a common deterministic reading. The seed can
have an arbitrary probability distribution. Here m=1/B and R=T/m. -/
theorem logarithmic {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (j : ℕ) (m α p T : ℝ) (hp : 1 < p) (hT : 1 ≤ T)
    (L U : ℝ → Ω → ℝ)
    (hm : 0 < m) (hm' : m < 1) (hj : 0 < j) (ha : α ≤ (1-m)^j)
    (hl : Measurable (L j)) (hu : Measurable (U j))
    (honest : ∀ t : ℝ, 1 < t → t ≤ T →
      (∫ x, FieldBridge.W m t x ∂FieldBridge.U) = t →
      (∫ x, FieldBridge.W m t x ^ p ∂FieldBridge.U) ≤ (1/m)^(p-1)*t^p →
      ((trials j).prod μ).real
        {z | ¬ (L (∑ i, FieldBridge.W m t (z.1 i)) z.2 ≤ t ∧
               t ≤ U (∑ i, FieldBridge.W m t (z.1 i)) z.2)} ≤ α)
    (hi : Integrable (fun ω => max (U j ω - L j ω) 0) μ) :
    m * Real.log T ≤ ∫ ω, max (U j ω - L j ω) 0 ∂μ := by
  refine bounded μ (L j) (U j) m T hT hl hu ?_ hi
  intro t ht htt
  obtain ⟨_,h1,_,h2⟩ := FieldBridge.drawMoments m t p hm hm' ht hp
  have hc := honest t ht htt h1 h2
  obtain ⟨hr, hr', _⟩ := HtBoundary.twoPoint m t 2 hm hm' ht one_lt_two
  let D := Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t)))
  let C := {ω | L j ω ≤ t ∧ t ≤ U j ω}
  have hC : MeasurableSet C :=
    (measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const hu)
  have hsub : D ×ˢ Cᶜ ⊆ {z : (Fin j → ℝ) × Ω |
      ¬ (L (∑ i, FieldBridge.W m t (z.1 i)) z.2 ≤ t ∧
         t ≤ U (∑ i, FieldBridge.W m t (z.1 i)) z.2)} := by
    rintro ⟨v,ω⟩ ⟨hv,hw⟩
    have hh (i : Fin j) : FieldBridge.W m t (v i) = 1 := by
      have hi' : v i ∈ Ioo 0 ((1-m)/(1-m/t)) := hv i (mem_univ i)
      simp [FieldBridge.W, FieldBridge.draw, Set.piecewise, hi']
    have hvv : (∑ i, FieldBridge.W m t (v i)) = (j:ℝ) := by simp [hh]
    simpa only [Set.mem_setOf_eq, hvv] using (show ¬ (L j ω ≤ t ∧ t ≤ U j ω) from hw)
  have hb := (measureReal_mono hsub (measure_ne_top ((trials j).prod μ) _)).trans (hc.trans ha)
  have hL : (trials j).real D = ((1-m)/(1-m/t))^j := allLow j _ hr hr'
  rw [measureReal_prod_prod, hL, measureReal_compl hC, measureReal_univ_eq_one] at hb
  exact HtBoundary.length m t (μ.real C) j hm hm' ht hj hb


end StressBridge
