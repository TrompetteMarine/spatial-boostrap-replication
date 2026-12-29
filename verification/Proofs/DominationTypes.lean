import Domination
open Finset
namespace Domination

theorem expect_psd_cauchy : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
    (∀ x y, K x y = K y x) → (∀ x, 0 ≤ K x x) →
    ∀ z x : E, (K z x)^2 ≤ K z z * K x x := @psd_cauchy

theorem expect_null_iff : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
    (∀ x y, K x y = K y x) → (∀ x, 0 ≤ K x x) →
    ∀ z : E, K z z = 0 ↔ K z = 0 := @null_iff

theorem expect_range_iff :
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ),
    (∀ x y, K x y = K y x) →
    ((∀ x, K x = 0 → g x = 0) ↔ ∃ z, K z = g) := @range_iff

theorem expect_sharp_constant :
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ),
    (∀ x y, K x y = K y x) → (∀ x, 0 ≤ K x x) →
    ∀ z : E, K z = g →
      IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x, (g x)^2 ≤ C * K x x} (g z) := @sharp_constant

theorem expect_solution_independent :
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ),
    (∀ x y, K x y = K y x) → ∀ {z w : E}, K z = g → K w = g →
    g z = g w := @solution_independent

theorem expect_domination_iff :
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ),
    (∀ x y, K x y = K y x) → (∀ x, 0 ≤ K x x) →
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ x, (g x)^2 ≤ C * K x x) ↔
      (∀ x, K x = 0 → g x = 0)) := @domination_iff

theorem expect_joint_kernel :
    ∀ {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I]
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
    (∀ i x y, K i x y = K i y x) → (∀ i x, 0 ≤ K i x x) →
    ∀ z : E, (∑ i, K i) z = 0 ↔ ∀ i, K i z = 0 := @joint_kernel

theorem expect_window_bound :
    ∀ {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I] [FiniteDimensional ℝ E]
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ),
    (∀ i x y, K i x y = K i y x) → (∀ i x, 0 ≤ K i x x) →
    (∀ x, (∀ i, K i x = 0) → g x = 0) →
    ∃ z : E, (∑ i, K i) z = g ∧
      IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x, (g x)^2 ≤ C * ∑ i, K i x x} (g z) :=
  @window_bound

theorem expect_arbitrary_total :
    ∀ {E I : Type} [AddCommGroup E] [Module ℝ E]
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ),
    (∀ i x y, K i x y = K i y x) →
    (¬ ∀ x, (∀ i, K i x = 0) → g x = 0) →
    ∀ x : E, ∀ t : ℝ, ∃ y : E, g y = t ∧ ∀ i, K i y y = K i x x :=
  @arbitrary_total

theorem expect_two_sites : ∀ a : ℝ, a ≤ 1/4 →
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < twoQ a x y) ∧
    (∀ x y : ℝ, (x+y)^2 / 2 ≤ 4 * twoQ a x y) ∧
    ∃ t : ℝ, twoQ a 1 1 = twoQ a t (-t) ∧ (1+1:ℝ)^2 / 2 ≠ (t+(-t))^2 / 2 :=
  @two_sites

#print axioms psd_cauchy
#print axioms null_iff
#print axioms range_iff
#print axioms sharp_constant
#print axioms solution_independent
#print axioms domination_iff
#print axioms joint_kernel
#print axioms window_bound
#print axioms arbitrary_total
#print axioms two_sites
end Domination
