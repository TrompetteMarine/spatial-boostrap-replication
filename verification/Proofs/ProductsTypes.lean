import Products
open MeasureTheory ProbabilityTheory
namespace HtProd
theorem expect_product : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (X : Fin k → Ω → ℝ) (q : ℝ),
    iIndepFun X μ → (∀ i, Measurable (X i)) → (∀ i, Integrable (X i) μ) →
    (∀ i ω, 0 ≤ X i ω) → (∀ i, (∫ ω, X i ω ∂μ) ≤ q) →
    (∫ ω, ∏ i, X i ω ∂μ) ≤ q^k := @product
theorem expect_chernoff : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (X : Fin k → Ω → ℝ) (t K z : ℝ),
    0 < K → 0 ≤ t → iIndepFun X μ → (∀ i, Measurable (X i)) →
    (∀ i ω, 0 ≤ X i ω) → (∀ i, Integrable (X i) μ) →
    (∀ i, Integrable (fun ω => X i ω ^ 2) μ) →
    (∀ i, (∫ ω, X i ω ∂μ) = 1) → (∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ K) →
    Real.exp (-t*z) * μ.real {ω | (∑ i, X i ω) ≤ z} ≤
      (1 - (1-Real.exp (-t*K))/K)^k := @chernoff
#print axioms product
#print axioms chernoff
end HtProd
