import Tilt
open MeasureTheory
namespace Correlation17
/-- The gap and equality of all target readings under a sign reversal.
Here b is the mixed second moment. With standard Gaussian marginals it
is their correlation. The calculations do not require a density. -/
theorem paired {E I Ω : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) (x z : E)
    (U V : Ω → ℝ) (C b : ℝ)
    (hc : 0 ≤ C) (hx : ∀ i, Q i x z = 0) (hz : ∀ i, Q i z x = 0)
    (hu : Integrable (fun t => U t ^ 2) μ) (hv : Integrable (fun t => V t ^ 2) μ)
    (hi : Integrable (fun t => U t * V t) μ) (he : (∫ t, U t * V t ∂μ) = b) :
    let X := fun t => (Real.sqrt C/2) • (U t • x + V t • z)
    let Y := fun t => (Real.sqrt C/2) • (U t • x - V t • z)
    (∀ t i, Q i (X t) (X t) = Q i (Y t) (Y t)) ∧
     (∫ t, (g (X t))^2 ∂μ) - (∫ t, (g (Y t))^2 ∂μ) = C*b*(g x*g z) := by
  intro X Y
  constructor
  · intro t i
    exact congrFun (congrFun (congrFun
      (SensorTilt.readings Q x z U V (Real.sqrt C/2) hx hz) i) t) t
  · let D := fun t => (C/4*(g x)^2)*(U t)^2 + (C/4*(g z)^2)*(V t)^2
    let B := fun t => (C/2*g x*g z)*(U t*V t)
    have hD : Integrable D μ := (hu.const_mul _).add (hv.const_mul _)
    have hB : Integrable B μ := hi.const_mul _
    have hX (t) : (g (X t))^2 = D t + B t := by
      simp only [X,D,B,map_smul,map_add,smul_eq_mul,mul_pow,div_pow,Real.sq_sqrt hc]
      ring
    have hY (t) : (g (Y t))^2 = D t - B t := by
      simp only [Y,D,B,map_smul,map_sub,smul_eq_mul,mul_pow,div_pow,Real.sq_sqrt hc]
      ring
    simp_rw [hX,hY]
    rw [integral_add hD hB,integral_sub hD hB]
    unfold B
    rw [integral_const_mul, he]
    ring

/-- Expected log density ratio after cancellation of the two common
normalizing factors. This proves the integral identity bound only. -/
theorem cost {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (U V : Ω → ℝ)
    (b c : ℝ) (m : ℕ) (hi : Integrable (fun t => U t * V t) μ)
    (he : (∫ t, U t * V t ∂μ) = b)
    (hc : (m:ℝ)*b^2 = c^2) (hb : b^2 ≤ 1/2) :
    (m:ℝ)*(∫ t, ((U t^2+2*b*U t*V t+V t^2)-(U t^2-2*b*U t*V t+V t^2))/
        (2*(1-b^2)) ∂μ) ≤ 4*c^2 := by
  have hd : 0 < 1-b^2 := by linarith
  let k := 2*b/(1-b^2)
  have f (t : Ω) : ((U t^2+2*b*U t*V t+V t^2)-(U t^2-2*b*U t*V t+V t^2))/
        (2*(1-b^2)) = k*(U t*V t) := by unfold k; field_simp; ring
  have hi' : Integrable (fun t => k * (U t * V t)) μ := hi.const_mul _
  simp_rw [f]
  rw [integral_const_mul,he,show (m:ℝ)*(k*b) = 2*((m:ℝ)*b^2)/(1-b^2) by unfold k; ring,hc]
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg c)]
end Correlation17
