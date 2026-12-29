import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset
namespace FlatTop

/-- Product of two triangular lag weights. -/
noncomputable def tent (u v b : ℝ) : ℝ :=
  max (1 - u / b) 0 * max (1 - v / b) 0

/-- The uncentred flat-top weight at distances expressed in units of s. -/
noncomputable def flat (u v : ℝ) : ℝ :=
  tent u v 1 / 2 - 4 * tent u v 2 + 9 * tent u v 3 / 2

theorem innerSquare (u v : ℝ) (_hu : 0 ≤ u) (_hv : 0 ≤ v) (h : max u v ≤ 1) :
    flat u v = 1 := by
  obtain ⟨hu, hv⟩ := max_le_iff.mp h
  unfold flat tent
  rw [max_eq_left (show 0 ≤ 1-u/1 by linarith), max_eq_left (show 0 ≤ 1-v/1 by linarith),
      max_eq_left (show 0 ≤ 1-u/2 by linarith), max_eq_left (show 0 ≤ 1-v/2 by linarith),
      max_eq_left (show 0 ≤ 1-u/3 by linarith), max_eq_left (show 0 ≤ 1-v/3 by linarith)]
  ring

private theorem ordered (u v : ℝ) (hv : 0 ≤ v) (h : v ≤ u) :
    0 ≤ flat u v ∧ flat u v ≤ 3 / 2 := by
  rcases le_total u 1 with h1 | h1
  · rw [innerSquare u v (hv.trans h) hv (by rw [max_eq_left h]; exact h1)]
    norm_num
  unfold flat tent
  rw [max_eq_right (show 1-u/1 ≤ 0 by linarith), zero_mul]
  rcases le_total u 2 with h2 | h2
  · rw [max_eq_left (show 0 ≤ 1-u/2 by linarith), max_eq_left (show 0 ≤ 1-v/2 by linarith),
        max_eq_left (show 0 ≤ 1-u/3 by linarith), max_eq_left (show 0 ≤ 1-v/3 by linarith)]
    have low := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (h.trans h2))
    have high := mul_nonneg (sub_nonneg.mpr h1) hv
    constructor <;> linarith
  rw [max_eq_right (show 1-u/2 ≤ 0 by linarith), zero_mul]
  rcases le_total u 3 with h3 | h3
  · rw [max_eq_left (show 0 ≤ 1-u/3 by linarith), max_eq_left (show 0 ≤ 1-v/3 by linarith)]
    have low := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr (h.trans h3))
    have high := mul_nonneg (sub_nonneg.mpr h3) hv
    constructor <;> linarith
  rw [max_eq_right (show 1-u/3 ≤ 0 by linarith), zero_mul]
  norm_num

theorem globalBounds (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ flat u v ∧ flat u v ≤ 3 / 2 := by
  rcases le_total v u with h | h
  · exact ordered u v hv h
  · have symm : flat u v = flat v u := by unfold flat tent; ring
    rw [symm]
    exact ordered v u hu h

theorem attainedBounds : flat 2 0 = 3 / 2 ∧ flat 3 0 = 0 := by
  norm_num [flat, tent, max_def]

theorem normalizedBias (u v r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (_hr : 0 ≤ r) (hr : r < 1) :
    |(flat u v - r) / (1 - r) - 1| ≤ (if 1 < max u v then (1:ℝ) else 0) / (1 - r) := by
  have hd := sub_pos.mpr hr
  rw [div_sub_one hd.ne', abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  by_cases hx : 1 < max u v
  · rw [if_pos hx, abs_le]
    obtain ⟨hl, hh⟩ := globalBounds u v hu hv
    constructor <;> linarith
  · rw [if_neg hx, innerSquare u v hu hv (le_of_not_gt hx), sub_self, abs_zero]

/-- The correction for averaging over origins uses area A, independently of
    the number of frame locations. -/
theorem centeredIdentity (u v s A : ℝ) (_hs : 0 < s) (_ha : 0 < A) :
    (tent u v s - s^2/A) / 2 - 4 * (tent u v (2*s) - (2*s)^2/A) +
    9 * (tent u v (3*s) - (3*s)^2/A) / 2 =
    flat (u/s) (v/s) - 25*s^2/A := by
  unfold flat tent
  simp only [div_one, div_div, mul_comm s (2:ℝ), mul_comm s (3:ℝ)]
  ring

private theorem sumDiv {I : Type} [Fintype I] (f : I → ℝ) (b : ℝ) :
    (∑ i, f i) / b = ∑ i, f i / b := by
  simp only [div_eq_mul_inv, sum_mul]

/-- C includes the per-pair normalization. Neither its sign nor a finite range
    restriction is imposed. Q is specified only at the three requested sides. -/
theorem signedTail {I : Type} [Fintype I] (u v C : I → ℝ) (s A : ℝ) (Q : ℝ → ℝ)
    (hs : 0 < s) (ha : 0 < A) (hr : 25*s^2 < A) (hd : ∀ i, 0 ≤ u i ∧ 0 ≤ v i)
    (hq : ∀ b, b = s ∨ b = 2*s ∨ b = 3*s →
      Q b = ∑ i, (tent (u i) (v i) b - b^2/A) * C i) :
    |(Q s / 2 - 4 * Q (2*s) + 9 * Q (3*s) / 2) / (1 - 25*s^2/A) - ∑ i, C i| ≤
      (∑ i ∈ univ.filter (fun i => s < max (u i) (v i)), |C i|) / (1 - 25*s^2/A) := by
  let r := 25*s^2/A
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) ha.le
  have hr1 : r < 1 := (div_lt_iff₀ ha).mpr (by simpa using hr)
  have he :
      (Q s / 2 - 4 * Q (2*s) + 9 * Q (3*s) / 2) / (1 - 25*s^2/A) =
      ∑ i, ((flat (u i/s) (v i/s) - r) / (1 - r)) * C i := by
    rw [hq s (.inl rfl), hq (2*s) (.inr (.inl rfl)), hq (3*s) (.inr (.inr rfl))]
    simp only [sumDiv, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp [r]
    rw [← centeredIdentity (u i) (v i) s A hs ha]
    ring
  rw [he, ← sum_sub_distrib, sum_filter, sumDiv]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  have hx : 1 < max (u i/s) (v i/s) ↔ s < max (u i) (v i) := by
    simp only [lt_max_iff, lt_div_iff₀ hs, one_mul]
  have hi := normalizedBias (u i/s) (v i/s) r (div_nonneg (hd i).1 hs.le)
    (div_nonneg (hd i).2 hs.le) hr0 hr1
  simp only [hx] at hi
  rw [← sub_one_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_right hi (abs_nonneg (C i))).trans ?_
  by_cases h : s < max (u i) (v i)
  · rw [if_pos h, if_pos h]
    exact le_of_eq (by dsimp [r]; ring)
  · simp [h]
end FlatTop
