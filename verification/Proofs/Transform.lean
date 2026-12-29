import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset MeasureTheory
namespace SensorTransform

theorem rotation {I : Type} [Fintype I] (w x y : I → ℝ) :
    ((∑ i, w i * x i ^ 2) - (∑ i, w i * y i ^ 2))/2 =
    ∑ i, w i * ((x i+y i)*(x i-y i)/2) := by
  rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem weights {I : Type} [Fintype I] (w : I → ℝ) (F : ℝ)
    (hf : 0 < F) (hw : (∑ i, (w i)^2) = F^2) :
    (∀ i, 0 ≤ (w i)^2/F^2) ∧ (∑ i, (w i)^2/F^2) = 1 := by
  refine ⟨fun i => div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  simp only [div_eq_mul_inv, ← sum_mul, hw]
  exact mul_inv_cancel₀ (pow_ne_zero _ hf.ne')

theorem transform {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : I → ℝ) (X : I → Ω → ℝ) (L t : ℝ)
    (hn : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hi : ∀ i, Integrable (fun ω => Real.exp (X i ω)) μ)
    (hm : ∀ i, (∫ ω, Real.exp (X i ω) ∂μ) ≤ L) :
    μ.real {ω | t ≤ ∑ i, w i * X i ω} ≤ L / Real.exp t := by
  let Y (i : I) (ω : Ω) := w i * Real.exp (X i ω)
  have hy : ∀ i ∈ (univ : Finset I), Integrable (Y i) μ := fun i _ => (hi i).const_mul _
  have sub : {ω | t ≤ ∑ i, w i * X i ω} ⊆ {ω | Real.exp t ≤ ∑ i, Y i ω} := by
    intro ω h
    have hh := convexOn_exp.map_sum_le (t := univ) (p := fun i => X i ω)
      (fun i _ => hn i) hs (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hh
    exact (Real.exp_le_exp.mpr h).trans hh
  have pos : 0 ≤ᵐ[μ] (fun ω => ∑ i, Y i ω) :=
    ae_of_all μ fun ω => sum_nonneg fun i _ => mul_nonneg (hn i) (Real.exp_pos _).le
  refine (measureReal_mono sub).trans ((le_div_iff₀ (Real.exp_pos t)).mpr ?_)
  rw [mul_comm]
  refine (mul_meas_ge_le_integral_of_nonneg pos (integrable_finset_sum univ hy) _).trans ?_
  rw [integral_finset_sum univ hy]
  calc
    _ ≤ ∑ i, w i * L := by
      refine sum_le_sum fun i _ => ?_
      dsimp [Y]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hm i) (hn i)
    _ = L := by rw [← sum_mul, hs, one_mul]

theorem lowerTail {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : I → ℝ) (X : I → Ω → ℝ)
    (L u t α : ℝ) (hu : 0 < u) (hn : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hi : ∀ i, Integrable (fun ω => Real.exp (-u * X i ω)) μ)
    (hm : ∀ i, (∫ ω, Real.exp (-u * X i ω) ∂μ) ≤ L)
    (hb : L ≤ α * Real.exp (-u*t)) :
    μ.real {ω | (∑ i, w i * X i ω) ≤ t} ≤ α := by
  have h := transform μ w (fun i ω => -u*X i ω) L (-u*t) hn hs hi hm
  refine le_trans (measureReal_mono ?_) (h.trans ((div_le_iff₀ (Real.exp_pos _)).mpr hb))
  intro ω hω
  change -u*t ≤ ∑ i, w i * (-u*X i ω)
  have hh := mul_le_mul_of_nonpos_left (show (∑ i, w i*X i ω) ≤ t from hω) (neg_nonpos.mpr hu.le)
  rw [mul_sum] at hh
  exact hh.trans (le_of_eq (sum_congr rfl fun i _ => by ring))

theorem twoPoint {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A B E : Set Ω)
    (α d : ℝ) (ha : μ.real A ≤ α) (hb : ν.real B ≤ α) (ht : μ.real B ≤ ν.real B + d)
    (he : E ⊆ A ∪ B) : μ.real E ≤ 2*α+d := by
  exact (measureReal_mono he).trans ((measureReal_union_le _ _).trans (by linarith))
end SensorTransform
