import Correlation17
open MeasureTheory
namespace Correlation17

theorem expect_paired {E I Ω : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) (x z : E)
    (U V : Ω → ℝ) (C b : ℝ) :
    0 ≤ C → (∀ i, Q i x z = 0) → (∀ i, Q i z x = 0) →
    Integrable (fun t => U t ^ 2) μ → Integrable (fun t => V t ^ 2) μ →
    Integrable (fun t => U t * V t) μ → (∫ t, U t * V t ∂μ) = b →
    let X := fun t => (Real.sqrt C/2) • (U t • x + V t • z)
    let Y := fun t => (Real.sqrt C/2) • (U t • x - V t • z)
    (∀ t i, Q i (X t) (X t) = Q i (Y t) (Y t)) ∧
     (∫ t, (g (X t))^2 ∂μ) - (∫ t, (g (Y t))^2 ∂μ) = C*b*(g x*g z) :=
  paired μ Q g x z U V C b
#print axioms paired

theorem expect_cost {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (U V : Ω → ℝ)
    (b c : ℝ) (m : ℕ) :
    Integrable (fun t => U t * V t) μ → (∫ t, U t * V t ∂μ) = b →
    (m:ℝ)*b^2 = c^2 → b^2 ≤ 1/2 →
    (m:ℝ)*(∫ t, ((U t^2+2*b*U t*V t+V t^2)-(U t^2-2*b*U t*V t+V t^2))/
        (2*(1-b^2)) ∂μ) ≤ 4*c^2 :=
  cost μ U V b c m
#print axioms cost
end Correlation17
