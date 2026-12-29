import Mix
open MeasureTheory ProbabilityTheory Set
namespace SensorMix

theorem expect_overlap : ∀ {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset I) (w : I → ℝ) (L : I → Ω → ℝ) (K : I → I → ℝ),
    (∀ i ∈ s, 0 ≤ w i) →
    (∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => L i ω * L j ω) μ) →
    (∀ i ∈ s, ∀ j ∈ s, (∫ ω, L i ω * L j ω ∂μ) ≤ K i j) →
    Integrable (fun ω => (∑ i ∈ s, w i * L i ω)^2) μ ∧
    (∫ ω, (∑ i ∈ s, w i * L i ω)^2 ∂μ) ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j := @overlap

theorem expect_event : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Ω → ℝ) (ρ : ℝ), 0 ≤ ρ →
    Integrable M μ → Integrable (fun ω => M ω ^ 2) μ →
    (∫ ω, M ω ∂μ) = 1 → (∫ ω, M ω ^ 2 ∂μ) ≤ 1 + ρ^2 →
    ∀ A : Set Ω, MeasurableSet A →
    μ.real A ≤ (∫ ω, A.indicator M ω ∂μ) + ρ := @event

theorem expect_transfer : ∀ {Ω H I : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Measure H) (obs : H → Ω)
    (s : Finset I) (w : I → ℝ) (L : I → Ω → ℝ) (K : I → I → ℝ) (ρ : ℝ),
    0 ≤ ρ → (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i) = 1 →
    (∀ i ∈ s, Integrable (L i) μ) → (∀ i ∈ s, (∫ ω, L i ω ∂μ) = 1) →
    (∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => L i ω * L j ω) μ) →
    (∀ i ∈ s, ∀ j ∈ s, (∫ ω, L i ω * L j ω ∂μ) ≤ K i j) →
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j) ≤ 1 + ρ^2 →
    (∀ A : Set Ω, MeasurableSet A → η.real (obs ⁻¹' A) =
      ∫ ω, A.indicator (fun a => ∑ i ∈ s, w i * L i a) ω ∂μ) →
    ∀ A : Set Ω, MeasurableSet A → μ.real A ≤ η.real (obs ⁻¹' A) + ρ := @transfer
#print axioms overlap
#print axioms event
#print axioms transfer
end SensorMix
