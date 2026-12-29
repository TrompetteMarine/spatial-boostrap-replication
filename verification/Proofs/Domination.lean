import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! I013, (5.1) and the two-site example of section 6.
Write a real symmetric matrix as its bilinear form, and the normalized sum
as a real linear functional g. Thus K z = g is the matrix equation K z = g
in orthonormal coordinates. Every solution gives the same scalar g z.
Choosing the minimum-norm solution recovers gᵀ K⁺ g, but the proof only
needs the equivalent range characterization. -/
namespace Domination

open Finset

section Forms
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Cauchy–Schwarz directly from the quadratic discriminant. -/
theorem psd_cauchy (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, K x y = K y x) (hp : ∀ x, 0 ≤ K x x) (z x : E) :
    (K z x)^2 ≤ K z z * K x x := by
  have hd : discrim (K z z) (2 * K z x) (K x x) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h := hp (t • z + x)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hs x z] at h
    linarith only [h]
  unfold discrim at hd
  linarith only [hd]

theorem null_iff (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, K x y = K y x) (hp : ∀ x, 0 ≤ K x x) (z : E) :
    K z z = 0 ↔ K z = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have hb := psd_cauchy K hs hp z x
    rw [h, zero_mul] at hb
    change K z x = 0
    exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
  · intro h
    rw [h, LinearMap.zero_apply]

theorem range_iff [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, K x y = K y x) :
    (∀ x, K x = 0 → g x = 0) ↔ ∃ z, K z = g := by
  have hflip : K.flip = K := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact hs y x
  have he := LinearMap.dualAnnihilator_ker_eq_range_flip (B := K)
  rw [hflip] at he
  change _ ↔ g ∈ LinearMap.range K
  rw [← he, Submodule.mem_dualAnnihilator]
  exact Iff.rfl

theorem sharp_constant (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, K x y = K y x) (hp : ∀ x, 0 ≤ K x x)
    (z : E) (hz : K z = g) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x, (g x)^2 ≤ C * K x x} (g z) := by
  subst g
  refine ⟨⟨hp z, psd_cauchy K hs hp z⟩, ?_⟩
  intro C hC
  rcases (hp z).eq_or_lt with he | ht
  · exact he.symm.le.trans hC.1
  · apply le_of_mul_le_mul_right _ ht
    simpa only [pow_two] using hC.2 z

theorem solution_independent (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, K x y = K y x) {z z' : E} (hz : K z = g) (hz' : K z' = g) :
    g z = g z' := by
  calc
    g z = K z' z := by rw [hz']
    _ = K z z' := hs z' z
    _ = g z' := by rw [hz]

theorem domination_iff [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, K x y = K y x) (hp : ∀ x, 0 ≤ K x x) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x, (g x)^2 ≤ C * K x x) ↔
    (∀ x, K x = 0 → g x = 0) := by
  constructor
  · rintro ⟨C, _, hC⟩ x hx
    have h := hC x
    rw [hx, LinearMap.zero_apply, mul_zero] at h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  · intro h
    obtain ⟨z, hz⟩ := (range_iff K g hs).mp h
    exact ⟨g z, (sharp_constant K g hs hp z hz).1⟩

end Forms

section Windows
variable {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I]

/-- Passing to the sum loses no information about the common nullspace. -/
theorem joint_kernel (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ i x y, K i x y = K i y x) (hp : ∀ i x, 0 ≤ K i x x) (z : E) :
    (∑ i, K i) z = 0 ↔ ∀ i, K i z = 0 := by
  constructor
  · intro h
    have hz : (∑ i, K i z z) = 0 := by
      have hh := DFunLike.congr_fun h z
      simpa only [LinearMap.sum_apply, LinearMap.zero_apply] using hh
    intro i
    exact (null_iff (K i) (hs i) (hp i) z).mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => hp j z)).mp hz i (mem_univ i))
  · intro h
    simp only [LinearMap.sum_apply, h, sum_const_zero]

theorem window_bound [FiniteDimensional ℝ E]
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hs : ∀ i x y, K i x y = K i y x) (hp : ∀ i x, 0 ≤ K i x x)
    (ann : ∀ x, (∀ i, K i x = 0) → g x = 0) :
    ∃ z, (∑ i, K i) z = g ∧
      IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x, (g x)^2 ≤ C * ∑ i, K i x x} (g z) := by
  have sym : ∀ x y, (∑ i, K i) x y = (∑ i, K i) y x := by
    intro x y
    simp only [LinearMap.sum_apply]
    exact sum_congr rfl fun i _ => hs i x y
  have pos : ∀ x, 0 ≤ (∑ i, K i) x x := by
    intro x
    simp only [LinearMap.sum_apply]
    exact sum_nonneg fun i _ => hp i x
  obtain ⟨z, hz⟩ := (range_iff _ g sym).mp
    (fun x hx => ann x ((joint_kernel K hs hp x).mp hx))
  refine ⟨z, hz, ?_⟩
  simpa only [LinearMap.sum_apply] using sharp_constant _ g sym pos z hz

omit [Fintype I] in
/-- Without annihilation the total can be set to *any* real value without
    changing any of the window readings. -/
theorem arbitrary_total (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hs : ∀ i x y, K i x y = K i y x)
    (bad : ¬ ∀ x, (∀ i, K i x = 0) → g x = 0) :
    ∀ x : E, ∀ t : ℝ, ∃ y : E, g y = t ∧ ∀ i, K i y y = K i x x := by
  obtain ⟨h, hh⟩ := not_forall.mp bad
  obtain ⟨hk, hg⟩ := _root_.not_imp.mp hh
  intro x t
  refine ⟨x + ((t - g x) / g h) • h, ?_, ?_⟩
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg]
    ring
  · intro i
    have hz : K i x h = 0 := by rw [hs, hk, LinearMap.zero_apply]
    simp [map_add, map_smul, hk, hz]

end Windows

/-- Two sites separated by at least the window side. The normalized squared
    total is (x+y)^2/2 and the centring fraction a = (b/H)^2 lies in [0,1/4]. -/
noncomputable def twoQ (a x y : ℝ) : ℝ :=
  (x^2 + y^2) / 2 - a * ((x+y)^2 / 2)

/-- A positive-definite window can dominate the target without identifying it. -/
theorem two_sites (a : ℝ) (ha : a ≤ 1/4) :
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < twoQ a x y) ∧
    (∀ x y : ℝ, (x+y)^2 / 2 ≤ 4 * twoQ a x y) ∧
    ∃ t : ℝ, twoQ a 1 1 = twoQ a t (-t) ∧ (1+1:ℝ)^2 / 2 ≠ (t+(-t))^2 / 2 := by
  have low (x y : ℝ) : (x^2+y^2)/4 ≤ twoQ a x y := by
    unfold twoQ
    linarith only [sq_nonneg (x-y), mul_le_mul_of_nonneg_right ha (sq_nonneg (x+y))]
  refine ⟨?_, ?_, Real.sqrt (1-2*a), ?_, ?_⟩
  · intro x y e
    apply lt_of_lt_of_le _ (low x y)
    rcases e with h | h
    · linarith only [sq_pos_of_ne_zero h, sq_nonneg y]
    · linarith only [sq_pos_of_ne_zero h, sq_nonneg x]
  · intro x y
    linarith only [low x y, sq_nonneg (x-y)]
  · unfold twoQ
    have hu := Real.sq_sqrt (show 0 ≤ 1-2*a by linarith)
    linarith only [hu]
  · norm_num

end Domination
