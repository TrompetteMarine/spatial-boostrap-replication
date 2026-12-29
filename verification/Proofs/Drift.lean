import Mathlib.Probability.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open MeasureTheory
namespace DriftAudit
theorem threeMeans (a b t x y z r s h : ℝ) (hx : |x-a| ≤ r) (hy : |y-b| ≤ s)
    (hz : |z-t| ≤ h) :
    |(a+b)-t| ≤ |x+y-z| + (r+s+h) := by
  obtain ⟨x₁,x₂⟩ := abs_le.mp hx
  obtain ⟨y₁,y₂⟩ := abs_le.mp hy
  obtain ⟨z₁,z₂⟩ := abs_le.mp hz
  have hh := le_abs_self (x+y-z)
  have hn := neg_le_abs (x+y-z)
  apply abs_le.mpr
  constructor <;> linarith

theorem calibrate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ) (a b t r s h α : ℝ)
    (hx : μ.real {ω | r < |X ω-a|} ≤ α/3)
    (hy : μ.real {ω | s < |Y ω-b|} ≤ α/3)
    (hz : μ.real {ω | h < |Z ω-t|} ≤ α/3) :
    μ.real {ω | |X ω+Y ω-Z ω|+(r+s+h) < |a+b-t|} ≤ α := by
  have hb := (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hx hy)) hz)
  refine (measureReal_mono ?_).trans (hb.trans (by linarith))
  intro ω hω
  change (r < |X ω-a| ∨ s < |Y ω-b|) ∨ h < |Z ω-t|
  by_contra! hbad
  exact not_lt_of_ge (threeMeans a b t (X ω) (Y ω) (Z ω) r s h
    hbad.1.1 hbad.1.2 hbad.2) hω

theorem excess (a b t x y z r s h : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    max (|x+y-z| + (r+s+h) - |a+b-t|) 0 ≤
      |x-a| + |y-b| + |z-t| + (r+s+h) := by
  apply max_le
  · have hb := threeMeans x y z a b t |x-a| |y-b| |z-t|
      (abs_sub_comm a x).le (abs_sub_comm b y).le (abs_sub_comm t z).le
    linarith
  · positivity

theorem coupled {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U V : Ω → ℝ) (α d e : ℝ) (hd : 0 ≤ d)
    (hu : Integrable (fun ω => max (U ω) 0) μ) (hv : μ.real {ω | V ω < d} ≤ α)
    (he : μ.real {ω | U ω ≠ V ω} ≤ e) :
    d * (1-α-e) ≤ ∫ ω, max (U ω) 0 ∂μ := by
  have hb := (measureReal_union_le _ _).trans (add_le_add hv he)
  let A := {ω | d ≤ max (U ω) 0}
  have hlo : μ.real Set.univ ≤ μ.real A + (α+e) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hb))
    intro ω _
    change d ≤ max (U ω) 0 ∨ V ω < d ∨ U ω ≠ V ω
    by_cases h : V ω < d
    · exact .inr (.inl h)
    by_cases hu' : U ω = V ω
    · exact .inl ((le_of_not_gt h).trans (hu'.ge.trans (le_max_left _ _)))
    exact .inr (.inr hu')
  rw [measureReal_univ_eq_one] at hlo
  exact (mul_le_mul_of_nonneg_left (show 1-α-e ≤ μ.real A by linarith) hd).trans
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => le_max_right _ _) hu d)

theorem maskMoment (e scale ν : ℝ) (he : 0 < e) (hν : 1 < ν) (hs : 0 ≤ scale) :
    e * (scale * e ^ (-(1:ℝ)/ν)) ^ ν = scale ^ ν := by
  have hv : ν ≠ 0 := by linarith
  rw [Real.mul_rpow hs (Real.rpow_nonneg he.le _), ← Real.rpow_mul he.le,
    div_mul_cancel₀ _ hv, Real.rpow_neg_one]
  field_simp

theorem gap (e ν : ℝ) (he : 0 < e) :
    e * e ^ (-(1:ℝ)/ν) = e ^ (1-1/ν) := by
  rw [sub_eq_add_neg, ← neg_div, Real.rpow_add he, Real.rpow_one]
end DriftAudit
