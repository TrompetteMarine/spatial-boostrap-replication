import Boundary
open MeasureTheory
namespace HtBoundary
theorem expect_twoPoint : ∀ (m t p : ℝ), 0 < m → m < 1 → 1 < t → 1 < p →
    let a := m/t
    let r := (1-m)/(1-a)
    0 < r ∧ r < 1 ∧ (1-m) < r ∧ r*a+(1-r)*1 = m ∧
      r*a^p+(1-r)*1 ≤ m := @twoPoint

theorem expect_det : ∀ (m α U : ℝ) (k : ℕ), 0 < m → m < 1 → 0 < k →
    (∀ t : ℝ, 1 < t → U < t → ((1-m)/(1-m/t))^k ≤ α) →
    (1-m)^k < α := @det

theorem expect_length : ∀ (m t δ : ℝ) (k : ℕ), 0 < m → m < 1 → 1 < t → 0 < k →
    ((1-m)/(1-m/t))^k * (1-δ) ≤ (1-m)^k → m/t ≤ δ := @length

theorem expect_noUpper : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (α a : ℝ), 0 < a →
    (∀ t : ℝ, 1 < t → a * μ.real {ω | U ω < t} ≤ α) → a ≤ α := @noUpper

theorem expect_contamination : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (α : ℝ) (k : ℕ),
    (∀ r : ℝ, 0 < r → r < 1 → ∀ t : ℝ, 1 < t → r^k * μ.real {ω | U ω < t} ≤ α) →
    1 ≤ α := @contamination
#print axioms twoPoint
#print axioms det
#print axioms length
#print axioms noUpper
#print axioms contamination
end HtBoundary
