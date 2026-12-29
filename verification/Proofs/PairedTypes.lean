import Paired
open MeasureTheory ProbabilityTheory
namespace PairAudit
theorem expect_scale : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {j : ℕ} (D : Fin j → Ω → ℝ) (u q l β : ℝ),
    0 < u → iIndepFun D μ → (∀ i, Measurable (D i)) →
    (∀ i ω, 0 ≤ D i ω) → (∀ i, (∫ ω, Real.exp (-u * D i ω) ∂μ) ≤ l) →
    l^j ≤ Real.exp (-u*(j*q))*β →
    μ.real {ω | (∑ i, D i ω) ≤ (j:ℝ)*q} ≤ β := @scale
theorem expect_cover : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {j : ℕ} (D : Fin j → Ω → ℝ)
    (U : Ω → ℝ) (u q l β F c θ : ℝ), 0 < j → 0 < u → 0 < q → 0 ≤ F → 0 ≤ c →
    iIndepFun D μ → (∀ i, Measurable (D i)) → (∀ i ω, 0 ≤ D i ω) →
    (∀ i, (∫ ω, Real.exp (-u * D i ω) ∂μ) ≤ l) → l^j ≤ Real.exp (-u*(j*q))*β →
    μ.real {ω | c*F < |U ω - θ|} ≤ β →
    μ.real {ω | c*F * Real.sqrt ((∑ i, D i ω) / ((j:ℝ)*q)) < |U ω - θ|} ≤ 2*β := @cover
theorem expect_meanRadius : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {j : ℕ} (D : Fin j → Ω → ℝ) (b : ℝ),
    0 < j → 0 ≤ b → (∀ i, Integrable (D i) μ) → (∀ i ω, 0 ≤ D i ω) →
    (∀ i, (∫ ω, D i ω ∂μ) = 1) →
    (∫ ω, b * Real.sqrt ((∑ i, D i ω) / (j:ℝ)) ∂μ) ≤ b := @meanRadius
#print axioms scale
#print axioms cover
#print axioms meanRadius
end PairAudit
