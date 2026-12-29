import Kernel
open Finset
namespace FlatTop

/- Independent statements in raw formulas. All positive parts include their kinks. -/
theorem expect_innerSquare : ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → max u v ≤ 1 →
    let t : ℝ → ℝ := fun b => max (1 - u / b) 0 * max (1 - v / b) 0
    t 1 / 2 - 4 * t 2 + 9 * t 3 / 2 = 1 :=
  @innerSquare

theorem expect_globalBounds : ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v →
    let t : ℝ → ℝ := fun b => max (1 - u / b) 0 * max (1 - v / b) 0
    let L := t 1 / 2 - 4 * t 2 + 9 * t 3 / 2
    0 ≤ L ∧ L ≤ 3 / 2 :=
  @globalBounds

theorem expect_attainedBounds :
    let t : ℝ → ℝ → ℝ := fun x b => max (1 - x / b) 0 * max (1 - (0:ℝ) / b) 0
    let L : ℝ → ℝ := fun x => t x 1 / 2 - 4 * t x 2 + 9 * t x 3 / 2
    L 2 = 3 / 2 ∧ L 3 = 0 :=
  @attainedBounds

theorem expect_normalizedBias : ∀ (u v r : ℝ), 0 ≤ u → 0 ≤ v → 0 ≤ r → r < 1 →
    let t : ℝ → ℝ := fun b => max (1 - u / b) 0 * max (1 - v / b) 0
    let L := t 1 / 2 - 4 * t 2 + 9 * t 3 / 2
    |(L - r) / (1 - r) - 1| ≤ (if 1 < max u v then (1:ℝ) else 0) / (1 - r) :=
  @normalizedBias

theorem expect_centeredIdentity : ∀ (u v s A : ℝ), 0 < s → 0 < A →
    let t : ℝ → ℝ := fun b => max (1 - (u / s) / b) 0 * max (1 - (v / s) / b) 0
    let f : ℝ → ℝ := fun b => max (1 - u / b) 0 * max (1 - v / b) 0 - b^2 / A
    f s / 2 - 4 * f (2*s) + 9 * f (3*s) / 2 =
      (t 1 / 2 - 4 * t 2 + 9 * t 3 / 2) - 25*s^2 / A :=
  @centeredIdentity

theorem expect_signedTail : ∀ {I : Type} [Fintype I] (u v C : I → ℝ) (s A : ℝ)
    (Q : ℝ → ℝ), 0 < s → 0 < A → 25*s^2 < A →
    (∀ i, 0 ≤ u i ∧ 0 ≤ v i) →
    (∀ b, b = s ∨ b = 2*s ∨ b = 3*s →
      Q b = ∑ i, (max (1 - u i / b) 0 * max (1 - v i / b) 0 - b^2 / A) * C i) →
    |(Q s / 2 - 4 * Q (2*s) + 9 * Q (3*s) / 2) / (1 - 25*s^2 / A) - ∑ i, C i| ≤
      (∑ i ∈ univ.filter (fun i => s < max (u i) (v i)), |C i|) / (1 - 25*s^2 / A) :=
  @signedTail

#print axioms innerSquare
#print axioms globalBounds
#print axioms attainedBounds
#print axioms normalizedBias
#print axioms centeredIdentity
#print axioms signedTail
end FlatTop
