import Boundary18
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Select19

theorem conditional {ι : Type} [Fintype ι] (p success : ι → ℝ) (i : ι) (s z M A q c : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hf : ∀ j, 0 ≤ success j) (hi : q ≤ p i) (hs : 0 ≤ s)
    (hz : 0 < z) (hu : z ≤ M) (ha : 0 ≤ A) (hq : 0 ≤ q) (hc : q*A = c)
    (hb : A*s < 1) (hg : min 1 (M*A*s/z) ≤ success i) :
    1 - (∑ j, p j * success j) ≤ max (1-c*s) 0 := by
  classical
  have rest (T : Finset ι) : 0 ≤ ∑ j ∈ T, p j * success j := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | @insert j T hj ih =>
      rw [Finset.sum_insert hj]
      exact add_nonneg (mul_nonneg (hp j) (hf j)) ih
  have lower : q * min 1 (M*A*s/z) ≤ ∑ j, p j * success j := by
    calc
      _ ≤ q * success i := mul_le_mul_of_nonneg_left hg hq
      _ ≤ p i * success i := mul_le_mul_of_nonneg_right hi (hf i)
      _ ≤ (∑ j ∈ Finset.univ.erase i, p j * success j) + p i * success i :=
        le_add_of_nonneg_left (rest (Finset.univ.erase i))
      _ = ∑ j, p j * success j :=
        Finset.sum_erase_add Finset.univ (fun j => p j * success j) (Finset.mem_univ i)
  exact (sub_le_sub_left lower 1).trans
    (Boundary18.gain s z M A q c hs hz hu ha hq hc hb)

end Select19
