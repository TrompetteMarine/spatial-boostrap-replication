import Fraction
open MeasureTheory
namespace SensorFraction
theorem expect_meanMoment : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (m ν K : ℝ), 0 < m →
    (∫ ω, |X ω| ^ ν ∂μ) ≤ 2*m*K^ν →
    (∫ ω, |X ω / m| ^ ν ∂μ) ≤ 2*K^ν / m ^ (ν-1) := @meanMoment
theorem expect_markov : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (ν r δ : ℝ), 0 < ν → 0 < r →
    Integrable (fun ω => |A ω| ^ ν) μ →
    (∫ ω, |A ω| ^ ν ∂μ) ≤ r^ν * δ →
    μ.real {ω | r < |A ω|} ≤ δ := @markov
theorem expect_block : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (m p l ν t K : ℝ),
    0 < m → 0 < p → 0 < l → m ≤ 2*p*l → 1 < ν → ν ≤ 2 → 0 < t → 0 < K →
    Integrable (fun ω => |A ω| ^ ν) μ →
    (∫ ω, |A ω| ^ ν ∂μ) ≤ 2*K^ν / l^(ν-1) →
    μ.real {ω | t * (K * (p/m)^(1-1/ν)) < |A ω|} ≤ 4 / t^ν := @block
theorem expect_radius : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (m ν η K : ℝ),
    0 < m → 1 < ν → 0 < η → 0 < K →
    Integrable (fun ω => |A ω| ^ ν) μ →
    (∫ ω, |A ω| ^ ν ∂μ) ≤ 2*K^ν / m^(ν-1) →
    μ.real {ω | (2/η)^(1/ν) * K / m^(1-1/ν) < |A ω|} ≤ η := @radius
#print axioms meanMoment
#print axioms markov
#print axioms block
#print axioms radius
end SensorFraction
