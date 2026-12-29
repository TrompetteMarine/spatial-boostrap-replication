import Scalar17
open MeasureTheory AuditBridge
namespace Scalar17
theorem expect_archive : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν α : ℝ) (T A : Sample μ ν) (θ b : ℝ),
    1 < ν → ν ≤ 2 → 0 < α → α ≤ 1 → |T.a + A.a - θ| ≤ b →
    let R := rad T α + rad A α + b
    let loss := fun ω => |avg T ω + avg A ω - θ|
    Integrable loss μ ∧ (∫ ω, loss ω ∂μ) ≤ R ∧
    μ.real {ω | R < loss ω} ≤ α := @archive
#print axioms archive

theorem expect_rates : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν α : ℝ) (T A : Sample μ ν) (C K s n b d : ℝ),
    0 < α → 0 < C → 0 < K → 0 < n → 0 < s → 0 ≤ b →
    T.K ≤ K*C*s/Real.sqrt n → A.K ≤ K*C → d ≤ 36/11*b →
    let a := 1 - 1/ν
    rad T α + rad A α + d ≤
    max ((6/α)^(1/ν)*K) (36/11) *
      (C/(A.n:ℝ)^a + (b + C*s/Real.sqrt n/(T.n:ℝ)^a)) := @rates
#print axioms rates
end Scalar17
