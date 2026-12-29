import Mathlib.Probability.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory
namespace SensorTilt

/-- All entries of every released matrix are unchanged after flipping the second latent vector. -/
theorem readings {V J I : Type} [AddCommGroup V] [Module ℝ V]
    (A : J → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x h : V) (U V' : I → ℝ) (c : ℝ)
    (hx : ∀ j, A j x h = 0) (hh : ∀ j, A j h x = 0) :
    (fun j i k => A j (c • (U i • x + V' i • h)) (c • (U k • x + V' k • h))) =
    (fun j i k => A j (c • (U i • x - V' i • h)) (c • (U k • x - V' k • h))) := by
  funext j i k
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul, hx j, hh j]
  ring

/-- Every integrable test of the transcript has unchanged mean under the odd tilt. -/
theorem invisible {Ω E : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω ≃ᵐ Ω) (T : Ω → E) (w : Ω → ℝ) (f : E → ℝ) (τ : ℝ)
    (hR : MeasurePreserving R μ μ) (hT : ∀ ω, T (R ω) = T ω)
    (hw : ∀ ω, w (R ω) = -w ω) (h1 : Integrable (fun ω => f (T ω)) μ)
    (h2 : Integrable (fun ω => w ω * f (T ω)) μ) :
    (∫ ω, (1+τ*w ω) * f (T ω) ∂μ) = ∫ ω, f (T ω) ∂μ := by
  have hr := hR.integral_comp' (fun ω => w ω * f (T ω))
  simp only [hw, hT, neg_mul, integral_neg] at hr
  have h0 : (∫ ω, w ω * f (T ω) ∂μ) = 0 := by linarith
  simp only [add_mul, one_mul, mul_assoc]
  rw [integral_add h1 (h2.const_mul τ), integral_const_mul, h0, mul_zero, add_zero]

/-- Joint signed moment assuming independence and the two univariate moments. -/
theorem cross {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V S T : Ω → ℝ) (v b τ : ℝ)
    (hi : IndepFun U V μ)
    (hs : IndepFun (fun ω => S ω * U ω) (fun ω => T ω * V ω) μ)
    (hu : Integrable U μ) (hv : Integrable V μ)
    (h1 : Integrable (fun ω => S ω * U ω) μ)
    (h2 : Integrable (fun ω => T ω * V ω) μ)
    (h0 : (∫ ω, U ω ∂μ) = 0) (hx : (∫ ω, S ω * U ω ∂μ) = v)
    (hy : (∫ ω, T ω * V ω ∂μ) = b) :
    (∫ ω, (1 + τ * S ω * T ω) * U ω * V ω ∂μ) = τ * v * b := by
  have eq (ω) : (1 + τ * S ω * T ω) * U ω * V ω =
      U ω * V ω + τ * (S ω * U ω * (T ω * V ω)) := by ring
  simp only [eq]
  have hsplit := integral_add (hi.integrable_mul hu hv) ((hs.integrable_mul h1 h2).const_mul τ)
  simp only [Pi.mul_apply, integral_const_mul] at hsplit
  rw [hsplit]
  have h := hi.integral_mul_of_integrable hu hv
  have k := hs.integral_mul_of_integrable h1 h2
  change (∫ ω, U ω * V ω ∂μ) = (∫ ω, U ω ∂μ)*(∫ ω, V ω ∂μ) at h
  change (∫ ω, S ω*U ω*(T ω*V ω) ∂μ) = (∫ ω, S ω*U ω ∂μ)*(∫ ω, T ω*V ω ∂μ) at k
  rw [h, k, h0, hx, hy]
  ring

/-- The gap after projecting the rank-two site perturbation onto the total. -/
theorem project {ι : Type} (s : Finset ι) (g x h : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, g i * (c*(x i*h j+h i*x j)) * g j) =
    2*c*(∑ i ∈ s, g i*x i)*(∑ j ∈ s, g j*h j) := by
  have eq (i j) : g i * (c*(x i*h j+h i*x j)) * g j =
      c * ((g i*x i)*(g j*h j)) + c * ((g i*h i)*(g j*x j)) := by ring
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Random active count for covariance spikes of strength one half. -/
theorem spike (u e : ℝ) (m : ℕ) (hu : |u| ≤ 1) (he : 0 ≤ e) (h1 : e ≤ 1) :
    (1+e*(1/Real.sqrt (1-u^2/4)-1))^m ≤ Real.exp (m*e*u^2) := by
  have hu' : u^2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
  have h0 : 0 < 1-u^2/4 := by linarith
  have hy : 0 < Real.sqrt (1-u^2/4) := Real.sqrt_pos.2 h0
  have hx : 1/Real.sqrt (1-u^2/4) ≤ 1+u^2 := by
    apply (div_le_iff₀ hy).mpr
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt h0.le]
    have hq := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu')
    have hr := mul_nonneg (sq_nonneg (u^2)) (sub_nonneg.mpr hu')
    nlinarith [sq_nonneg u, sq_nonneg (u^2)]
  have hs : 0 ≤ 1+e*(1/Real.sqrt (1-u^2/4)-1) :=
    by nlinarith [mul_nonneg he (one_div_pos.mpr hy).le]
  rw [mul_assoc (m : ℝ), Real.exp_nat_mul]
  apply pow_le_pow_left₀ hs _ m
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hx he] :
    1+e*(1/Real.sqrt (1-u^2/4)-1) ≤ e*u^2+1) (Real.add_one_le_exp _)

/-- Active-count cross moment for odd tilts with sign correlation bounded by overlap. -/
theorem tilt (u b e τ : ℝ) (m : ℕ) (hb : |b| ≤ |u|) (he : 0 ≤ e) (hτ : |τ| ≤ 1) :
    (1+e*τ^2*b^2)^m ≤ Real.exp (m*e*u^2) := by
  have ht : τ^2 ≤ 1 := by nlinarith [sq_abs τ, abs_nonneg τ]
  have hb' : b^2 ≤ u^2 := sq_le_sq.mpr hb
  rw [mul_assoc (m : ℝ), Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity) _ m
  refine le_trans ?_ (Real.add_one_le_exp (e*u^2))
  rw [add_comm, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (sq_nonneg b) ht).trans hb') he) 1

theorem fourth (M : ℝ) (h : 1 ≤ M) : 1+4*(M-1) ≤ M^4 := by
  have := one_add_mul_le_pow (by linarith : -(2:ℝ) ≤ M-1) 4
  norm_num at this
  exact this
end SensorTilt
