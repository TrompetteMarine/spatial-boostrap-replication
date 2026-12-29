import Coverage
open MeasureTheory
namespace SensorCover
theorem expect_cross : ∀ (l u p q a b : ℝ), l ≤ a → a ≤ u → p ≤ b → b ≤ q →
    l-q ≤ a-b ∧ a-b ≤ u-p := @cross
theorem expect_triple : ∀ (a b c l u p q r s D : ℝ), 0 < D →
    l ≤ a → a ≤ u → p ≤ b → b ≤ q → r ≤ c → c ≤ s →
    (l/2-4*q+9*r/2)/D ≤ (a/2-4*b+9*c/2)/D ∧
    (a/2-4*b+9*c/2)/D ≤ (u/2-4*p+9*s/2)/D := @triple
theorem expect_joint : ∀ (w t e L U a b d v : ℝ),
    L ≤ t → t ≤ U → a ≤ e → e ≤ b → |w-t-e| ≤ d → |w-t| ≤ v → 0 ≤ w →
    max 0 (max (L+a-d) (L-v)) ≤ w ∧ w ≤ min (U+b+d) (U+v) := @joint
theorem expect_sensitivity : ∀ (w l u d : ℝ), 0 ≤ d →
    (max 0 (max (l-w) (w-u)) ≤ d ↔ l-d ≤ w ∧ w ≤ u+d) := @sensitivity
theorem expect_radius : ∀ (a t w v x r s d : ℝ), |a-v| ≤ r → |x-t| ≤ s →
    |w-t-v| ≤ d → |a+x-w| ≤ r+s+d := @radius
theorem expect_coverage : ∀ {Ω I J : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : I → Set Ω) (p : I → ℝ)
    (w : ℝ) (l u : Ω → J → ℝ) (q : Ω → Set J) (α : ℝ),
    (∀ i, μ.real (B i) ≤ p i) → (∑ i, p i) ≤ α →
    (∀ ω, (∀ i, ω ∉ B i) → ∀ j, l ω j ≤ w ∧ w ≤ u ω j) →
    μ.real {ω | ∃ j ∈ q ω, ¬ (l ω j ≤ w ∧ w ≤ u ω j)} ≤ α := @coverage
theorem expect_paired : ∀ (s q f c y w : ℝ), 0 ≤ s → 0 < q → 0 ≤ f → 0 ≤ c →
    q^2*f^2 ≤ s^2 → |y-w| ≤ c*f → |y-w| ≤ c*(s/q) := @paired
#print axioms cross
#print axioms triple
#print axioms joint
#print axioms sensitivity
#print axioms radius
#print axioms coverage
#print axioms paired
end SensorCover
