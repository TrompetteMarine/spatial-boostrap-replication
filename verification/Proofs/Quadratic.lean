import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory
namespace HtQuad

/-- A quadratic in x controls the negative exponential. It is exact at 0 and K.
Differentiate the gap with respect to the Laplace parameter. -/
theorem point (t x K : ℝ) (hK : 0 < K) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Real.exp (-t*x) ≤ 1 - ((2 - (2+t*K)*Real.exp (-t*K))/K)*x +
      ((1-(1+t*K)*Real.exp (-t*K))/K^2)*x^2 := by
  let f : ℝ → ℝ := fun s =>
    1 - ((2 - (2+s*K)*Real.exp (-s*K))/K)*x +
      ((1-(1+s*K)*Real.exp (-s*K))/K^2)*x^2 - Real.exp (-s*x)
  have hd (s : ℝ) : HasDerivAt f
      (x * (Real.exp (-s*x) - ((-s*x + s*K)+1)*Real.exp (-s*K))) s := by
    have I := hasDerivAt_id' s
    have E := (I.neg.mul_const K).exp
    have A := ((((I.mul_const K).const_add 2).mul E).const_sub 2).div_const K
    have B := ((((I.mul_const K).const_add 1).mul E).const_sub 1).div_const (K^2)
    have D := (((A.mul_const x).const_sub 1).add (B.mul_const (x^2))).sub
      (I.neg.mul_const x).exp
    refine D.congr_deriv ?_
    field_simp [hK.ne']
    ring
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    apply mul_nonneg hx
    apply sub_nonneg.mpr
    calc
      _ ≤ Real.exp (-s*x + s*K) * Real.exp (-s*K) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (-s*x) := by rw [← Real.exp_add]; congr 1; ring
  have hz : f 0 = 0 := by simp [f]
  exact sub_nonneg.mp (hz ▸ hm ht : 0 ≤ f t)

/-- Under a unit mean and bounded second moment the corresponding
two-point law maximizes the Laplace transform for each t ≥ 0. -/
theorem laplace {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (t K : ℝ) (hK : 0 < K) (ht : 0 ≤ t)
    (hx : ∀ ω, 0 ≤ X ω) (hi : Integrable X μ)
    (hi2 : Integrable (fun ω => X ω ^ 2) μ)
    (h1 : (∫ ω, X ω ∂μ) = 1) (h2 : (∫ ω, X ω ^ 2 ∂μ) ≤ K) :
    (∫ ω, Real.exp (-t*X ω) ∂μ) ≤ 1 - (1-Real.exp (-t*K))/K := by
  let A := (2 - (2+t*K)*Real.exp (-t*K))/K
  let B := (1-(1+t*K)*Real.exp (-t*K))/K^2
  have hb : 0 ≤ B := by
    apply div_nonneg _ (sq_nonneg K)
    apply sub_nonneg.mpr
    rw [add_comm, neg_mul, Real.exp_neg]
    exact mul_inv_le_one_of_le₀ (Real.add_one_le_exp _) (Real.exp_pos _).le
  have hc : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have he : Integrable (fun ω => Real.exp (-t*X ω)) μ := by
    refine hc.mono' (Real.continuous_exp.comp_aestronglyMeasurable
      (hi.aestronglyMeasurable.const_mul (-t))) (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hx ω))
  have hl := hc.sub' (hi.const_mul A)
  have hr := hi2.const_mul B
  calc
    _ ≤ ∫ ω, 1 - A*X ω + B*(X ω)^2 ∂μ :=
      integral_mono he (hl.add hr) (fun ω => point t (X ω) K hK ht (hx ω))
    _ = 1 - A*1 + B*(∫ ω, X ω ^ 2 ∂μ) := by
      rw [integral_add hl hr, integral_sub hc (hi.const_mul A), integral_const,
        measureReal_univ_eq_one, one_smul, integral_const_mul, integral_const_mul, h1]
    _ ≤ 1 - A*1 + B*K := add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hb)
    _ = _ := by
      dsimp [A, B]
      field_simp [hK.ne']
      ring

end HtQuad
