import Moment
open MeasureTheory ProbabilityTheory
namespace HtMoment
theorem expect_major : ∀ (p y : ℝ), 1 < p → 0 ≤ y →
    max (1 - (p/(p-1))*y) 0 ≤ 1 - (p/(p-1))*y + (1/(p-1))*y^p := @major
theorem expect_factor : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (p m : ℝ),
    1 < p → Measurable Y → (∀ ω, 0 ≤ Y ω) → Integrable Y μ →
    Integrable (fun ω => Y ω ^ p) μ → (∫ ω, Y ω ∂μ) = m →
    (∫ ω, Y ω ^ p ∂μ) ≤ m →
    (∫ ω, max (1 - (p/(p-1))*Y ω) 0 ∂μ) ≤ 1-m := @factor
theorem expect_hinge : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (X : Fin k → Ω → ℝ) (p m : ℝ),
    1 < p → iIndepFun X μ → (∀ i, Measurable (X i)) → (∀ i ω, 0 ≤ X i ω) →
    (∀ i, Integrable (X i) μ) → (∀ i, Integrable (fun ω => X i ω ^ p) μ) →
    (∀ i, (∫ ω, X i ω ∂μ) = m) → (∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ m) →
    (∫ ω, max (1 - (p/(p-1))*(∑ i, X i ω)) 0 ∂μ) ≤ (1-m)^k := @hinge
theorem expect_failure : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (X : Fin k → Ω → ℝ) (p m α : ℝ),
    1 < p → 0 < α → (1-m)^k < α →
    iIndepFun X μ → (∀ i, Measurable (X i)) → (∀ i ω, 0 ≤ X i ω) →
    (∀ i, Integrable (X i) μ) → (∀ i, Integrable (fun ω => X i ω ^ p) μ) →
    (∀ i, (∫ ω, X i ω ∂μ) = m) → (∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ m) →
    μ.real {ω | (p/(p-1))*(∑ i, X i ω) < 1 - (1-m)^k/α} ≤ α := @failure
#print axioms major
#print axioms factor
#print axioms hinge
#print axioms failure
end HtMoment
