import WageBridge
open Finset
namespace WageBridge

theorem expect_first_unique : ∀ {I : Type} [LinearOrder I] {f : I → ℝ} {t : ℝ} {i j : I},
    First f t i → First f t j → i = j := @first_unique

theorem expect_first_sandwich : ∀ {I : Type} [Preorder I] {f lo hi : I → ℝ} {t : ℝ} {i : I},
    (∀ j, lo j ≤ f j) → (∀ j, f j ≤ hi j) →
    First lo t i → First hi t i → First f t i := @first_sandwich

theorem expect_first_square_iff : ∀ {I : Type} [Preorder I] (f : I → ℝ) (p : ℝ) (i : I),
    (∀ j, 0 ≤ f j) → 0 ≤ p → (First (fun j => (f j)^2) (p^2) i ↔ First f p i) :=
  @first_square_iff

theorem expect_weighted_error : ∀ {B : Type} (s : Finset B) (a x y : B → ℝ) (e : ℝ),
    (∀ b ∈ s, |x b - y b| ≤ e) →
    |(∑ b ∈ s, a b * x b) - ∑ b ∈ s, a b * y b| ≤ e * ∑ b ∈ s, |a b| :=
  @weighted_error

theorem expect_two_rounds : ∀ {B : Type} (s : Finset B) (a Q M Y : B → ℝ) (e₁ e₂ : ℝ),
    (∀ b ∈ s, |M b - Q b| ≤ e₁) → (∀ b ∈ s, |Y b - M b| ≤ e₂) →
    |(∑ b ∈ s, a b * Y b) - ∑ b ∈ s, a b * Q b| ≤ (e₁ + e₂) * ∑ b ∈ s, |a b| :=
  @two_rounds

theorem expect_quantile_certificate :
    ∀ {I B : Type} [Preorder I] (s : Finset B) (a : B → ℝ) (f : I → ℝ)
      (Q M Y : I → B → ℝ) (p : ℝ) (i : I) (d : ℕ),
    (∀ t, 0 ≤ f t) → 0 ≤ p →
    (∀ t, (∑ b ∈ s, a b * Q t b) = (f t)^2) →
    (∀ t b, b ∈ s → |M t b - Q t b| ≤ 1 / (2 * 10^16)) →
    (∀ t b, b ∈ s → |Y t b - M t b| ≤ 1 / (2 * 10^d)) →
    First (fun t => (∑ b ∈ s, a b * Y t b) - tolerance s a d) (p^2) i →
    First (fun t => (∑ b ∈ s, a b * Y t b) + tolerance s a d) (p^2) i →
    First f p i := @quantile_certificate

theorem expect_local_amplification :
    |localCoef 32 1| + |localCoef 40 (-3)| + |localCoef 48 3| + |localCoef 56 (-1)| =
      820260000 / 11 := @local_amplification

theorem expect_wide_amplification :
    |tripleCoef 8400 (1/2)| + |tripleCoef 8400 (-4)| + |tripleCoef 8400 (9/2)| =
      324 / 11 := @wide_amplification

theorem expect_intermediate_amplification :
    |tripleCoef 4200 (1/2)| + |tripleCoef 4200 (-4)| + |tripleCoef 4200 (9/2)| =
      1296 / 119 := @intermediate_amplification

theorem expect_local_tolerance : ∀ (d : ℕ), tolerance localWidths localA d =
    (1 / (2 * 10^16) + 1 / (2 * 10^d)) * (820260000 / 11) := @local_tolerance

theorem expect_wide_tolerance : ∀ (d : ℕ), tolerance wideWidths wideA d =
    (1 / (2 * 10^16) + 1 / (2 * 10^d)) * (324 / 11) := @wide_tolerance

theorem expect_local_identity : ∀ {P : Type} [Fintype P]
    (u v c : P → ℝ) (Q : ℝ → ℝ),
    (∀ j, ¬ (32 < max (u j) (v j) ∧ max (u j) (v j) < 56)) →
    (∀ b ∈ localWidths,
      Q b = ∑ j, c j * (max (1 - u j / b) 0 * max (1 - v j / b) 0 - b^2 / 50400^2)) →
    (∑ b ∈ localWidths, localA b * Q b) = ∑ j, c j := @local_identity

theorem expect_wide_identity : ∀ {P : Type} [Fintype P]
    (u v c : P → ℝ) (Q : ℝ → ℝ),
    (∀ j, 0 ≤ u j ∧ 0 ≤ v j) → (∀ j, max (u j) (v j) ≤ 8400) →
    (∀ b ∈ wideWidths,
      Q b = ∑ j, c j * (max (1 - u j / b) 0 * max (1 - v j / b) 0 - b^2 / 50400^2)) →
    (∑ b ∈ wideWidths, wideA b * Q b) = ∑ j, c j := @wide_identity

theorem expect_nearest_cell : ∀ (d : ℕ) (x : ℝ) (k : ℤ),
    (k : ℝ) - 1/2 ≤ 10^d * x → 10^d * x ≤ (k : ℝ) + 1/2 →
    |(k : ℝ) / 10^d - x| ≤ 1 / (2 * 10^d) := @nearest_cell

theorem expect_released_quantile :
    ∀ {I R : Type} [Preorder I] [Fintype R]
      (w : I → R → ℝ) (u v : R × R → ℝ) (s : Finset ℝ) (a : ℝ → ℝ)
      (Q M Y : I → ℝ → ℝ) (p : ℝ) (i : I) (d : ℕ),
    (∀ t r, 0 ≤ w t r) → 0 ≤ p →
    (∀ j, 0 ≤ u j ∧ 0 ≤ v j) →
    ((s = localWidths ∧ a = localA ∧
        ∀ j, ¬ (32 < max (u j) (v j) ∧ max (u j) (v j) < 56)) ∨
      (s = wideWidths ∧ a = wideA ∧ ∀ j, max (u j) (v j) ≤ 8400)) →
    (∀ t, ∀ b ∈ s, Q t b = ∑ j : R × R, (w t j.1 * w t j.2) *
      (max (1 - u j / b) 0 * max (1 - v j / b) 0 - b^2 / 50400^2)) →
    (∀ t b, b ∈ s → |M t b - Q t b| ≤ 1 / (2 * 10^16)) →
    (∀ t b, b ∈ s → |Y t b - M t b| ≤ 1 / (2 * 10^d)) →
    First (fun t => (∑ b ∈ s, a b * Y t b) - tolerance s a d) (p^2) i →
    First (fun t => (∑ b ∈ s, a b * Y t b) + tolerance s a d) (p^2) i →
    First (fun t => ∑ r, w t r) p i := @released_quantile

#print axioms first_unique
#print axioms first_sandwich
#print axioms first_square_iff
#print axioms weighted_error
#print axioms two_rounds
#print axioms quantile_certificate
#print axioms local_amplification
#print axioms wide_amplification
#print axioms intermediate_amplification
#print axioms local_tolerance
#print axioms wide_tolerance
#print axioms local_identity
#print axioms wide_identity
#print axioms nearest_cell
#print axioms released_quantile
end WageBridge
