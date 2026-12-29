import Quadratic
open MeasureTheory
namespace HtQuad
theorem expect_point : ∀ (t x K : ℝ), 0 < K → 0 ≤ t → 0 ≤ x →
    Real.exp (-t*x) ≤ 1 - ((2 - (2+t*K)*Real.exp (-t*K))/K)*x +
      ((1-(1+t*K)*Real.exp (-t*K))/K^2)*x^2 := @point

theorem expect_laplace : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (t K : ℝ), 0 < K → 0 ≤ t →
    (∀ ω, 0 ≤ X ω) → Integrable X μ → Integrable (fun ω => X ω ^ 2) μ →
    (∫ ω, X ω ∂μ) = 1 → (∫ ω, X ω ^ 2 ∂μ) ≤ K →
    (∫ ω, Real.exp (-t*X ω) ∂μ) ≤ 1 - (1-Real.exp (-t*K))/K := @laplace
#print axioms point
#print axioms laplace
end HtQuad
