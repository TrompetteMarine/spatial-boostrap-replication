import Risk
open MeasureTheory Set
namespace SensorRisk

theorem expect_testing : ∀ {Ω H T : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [PseudoMetricSpace T] (μ : Measure Ω) (η : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (obs : H → Ω) (alt : H → T) (x : T) (est : Ω → T) (δ ρ : ℝ),
    0 < δ → (∀ z, δ ≤ dist x (alt z)) →
    (∀ A : Set Ω, MeasurableSet A → μ.real A ≤ η.real (obs ⁻¹' A) + ρ) →
    MeasurableSet {ω | dist (est ω) x < δ/2} →
    Integrable (fun ω => dist (est ω) x) μ →
    Integrable (fun z => dist (est (obs z)) (alt z)) η →
    δ*(1-ρ)/4 ≤ max (∫ ω, dist (est ω) x ∂μ) (∫ z, dist (est (obs z)) (alt z) ∂η) := @testing

theorem expect_diameter : ∀ {Ω H T : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [PseudoMetricSpace T] (μ : Measure Ω) (η : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (obs : H → Ω) (alt : H → T) (x : T) (I : Ω → Set T)
    (D : Ω → ℝ) (δ ρ α : ℝ), 0 < δ → (∀ z, δ ≤ dist x (alt z)) →
    (∀ A : Set Ω, MeasurableSet A → μ.real A ≤ η.real (obs ⁻¹' A) + ρ) →
    MeasurableSet {ω | x ∈ I ω ∧ D ω < δ} →
    μ.real {ω | x ∉ I ω} ≤ α → η.real {z | alt z ∉ I (obs z)} ≤ α →
    (∀ ω a b, a ∈ I ω → b ∈ I ω → dist a b ≤ D ω) →
    (∀ ω, 0 ≤ D ω) → Integrable D μ →
    δ*(1-2*α-ρ) ≤ ∫ ω, D ω ∂μ := @diameter

theorem expect_expected : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (R : Ω → ℝ) (ν : ℝ) (p : ℕ),
    1 < ν → 2 ≤ p → Measurable R → (∀ ω, 0 ≤ R ω) →
    (∀ t : ℝ, 0 < t → μ.real {ω | t < R ω} ≤ (36*t^(-ν/2))^p) →
    Integrable R μ ∧ (∫ ω, R ω ∂μ) ≤ 1296 + 1296 * ((1296 : ℝ)^(1-ν)/(ν-1)) := @expected

#print axioms testing
#print axioms diameter
#print axioms expected
end SensorRisk
