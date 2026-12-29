import Mathlib.Data.Fintype.BigOperators
import Design
import Kernel
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! I013, section 7. A deterministic certificate for a quantile on a fixed grid.
The inputs to the certificate are a linear identity for the squared distribution
function and error bounds on both reporting steps. There is no assumption of
monotonicity of the rounded reconstruction and no inferential coverage claim. -/
namespace WageBridge
open Finset

/-- A crossing at i, strictly below the threshold at every earlier index. -/
def First {I : Type} [Preorder I] (f : I → ℝ) (t : ℝ) (i : I) : Prop :=
  t ≤ f i ∧ ∀ j, j < i → f j < t

theorem first_unique {I : Type} [LinearOrder I] {f : I → ℝ} {t : ℝ} {i j : I}
    (hi : First f t i) (hj : First f t j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((not_lt_of_ge hi.1) (hj.2 i hij))
  · exact hij
  · exact False.elim ((not_lt_of_ge hj.1) (hi.2 j hij))

theorem first_sandwich {I : Type} [Preorder I] {f lower upper : I → ℝ} {t : ℝ} {i : I}
    (hlo : ∀ j, lower j ≤ f j) (hhi : ∀ j, f j ≤ upper j)
    (hl : First lower t i) (hu : First upper t i) :
    First f t i :=
  ⟨hl.1.trans (hlo i), fun j hj => lt_of_le_of_lt (hhi j) (hu.2 j hj)⟩

theorem first_square_iff {I : Type} [Preorder I] (f : I → ℝ) (p : ℝ) (i : I)
    (hf : ∀ j, 0 ≤ f j) (hp : 0 ≤ p) :
    First (fun j => (f j)^2) (p^2) i ↔ First f p i := by
  unfold First
  simp only [sq_le_sq₀ hp (hf i), sq_lt_sq₀ (hf _) hp]

/-- Errors contributed by the individual widths, with coefficients of either sign. -/
theorem weighted_error {J : Type} (s : Finset J) (a x y : J → ℝ) (ε : ℝ)
    (h : ∀ j ∈ s, |x j - y j| ≤ ε) :
    |(∑ j ∈ s, a j * x j) - ∑ j ∈ s, a j * y j| ≤
      ε * ∑ j ∈ s, |a j| := by
  rw [← sum_sub_distrib, mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro j hj
  rw [← mul_sub, abs_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

/-- The first and second tolerances are absolute, not relative. -/
theorem two_rounds {J : Type} (s : Finset J) (a raw middle final : J → ℝ) (δ ε : ℝ)
    (h1 : ∀ j ∈ s, |middle j - raw j| ≤ δ)
    (h2 : ∀ j ∈ s, |final j - middle j| ≤ ε) :
    |(∑ j ∈ s, a j * final j) - ∑ j ∈ s, a j * raw j| ≤
      (δ + ε) * ∑ j ∈ s, |a j| := by
  apply weighted_error
  intro j hj
  have ha := abs_le.mp (h1 j hj)
  have hb := abs_le.mp (h2 j hj)
  rw [abs_le]
  constructor <;> linarith

noncomputable def tolerance {J : Type} (s : Finset J) (a : J → ℝ) (d : ℕ) : ℝ :=
  (1 / (2 * 10^16) + 1 / (2 * 10^d)) * ∑ j ∈ s, |a j|

/-- Once both error envelopes cross first at i, every compatible grid CDF
    has that same first crossing. The identity premise is essential. -/
theorem quantile_certificate {I J : Type} [Preorder I]
    (s : Finset J) (a : J → ℝ) (f : I → ℝ)
    (raw middle final : I → J → ℝ) (p : ℝ) (i : I) (d : ℕ)
    (hf : ∀ t, 0 ≤ f t) (hp : 0 ≤ p)
    (identity : ∀ t, (∑ j ∈ s, a j * raw t j) = (f t)^2)
    (h1 : ∀ t j, j ∈ s → |middle t j - raw t j| ≤ 1 / (2 * 10^16))
    (h2 : ∀ t j, j ∈ s → |final t j - middle t j| ≤ 1 / (2 * 10^d))
    (hl : First (fun t => (∑ j ∈ s, a j * final t j) - tolerance s a d) (p^2) i)
    (hu : First (fun t => (∑ j ∈ s, a j * final t j) + tolerance s a d) (p^2) i) :
    First f p i := by
  have hb (t : I) : |(∑ j ∈ s, a j * final t j) - (f t)^2| ≤ tolerance s a d := by
    rw [← identity t]
    exact two_rounds s a (raw t) (middle t) (final t) _ _ (h1 t) (h2 t)
  apply (first_square_iff f p i hf hp).mp
  refine first_sandwich ?_ ?_ hl hu
  · intro j
    dsimp
    linarith [(abs_le.mp (hb j)).2]
  · intro j
    dsimp
    linarith [(abs_le.mp (hb j)).1]

/-- Exact absolute coefficient sums from (2.1) and (3.1), in kilometres. -/
noncomputable def localCoef (b mult : ℚ) : ℚ :=
  (50400^2 * mult * b^2) / (6 * 8^3 * (4 * 32 + 6 * 8))

noncomputable def tripleCoef (s mult : ℚ) : ℚ :=
  mult / (1 - 25 * s^2 / 50400^2)

theorem local_amplification :
    |localCoef 32 1| + |localCoef 40 (-3)| + |localCoef 48 3| + |localCoef 56 (-1)| =
      820260000 / 11 := by
  norm_num [localCoef, abs_eq_max_neg, max_def]

theorem wide_amplification :
    |tripleCoef 8400 (1/2)| + |tripleCoef 8400 (-4)| + |tripleCoef 8400 (9/2)| =
      324 / 11 := by
  norm_num [tripleCoef, abs_eq_max_neg, max_def]

theorem intermediate_amplification :
    |tripleCoef 4200 (1/2)| + |tripleCoef 4200 (-4)| + |tripleCoef 4200 (9/2)| =
      1296 / 119 := by
  norm_num [tripleCoef, abs_eq_max_neg, max_def]


/- Real-valued versions of the two decoders. Keeping only the indicated widths
   prevents an unstated assumption about access to any other measurements. -/
noncomputable def localWidths : Finset ℝ := {32, 40, 48, 56}
noncomputable def wideWidths : Finset ℝ := {8400, 16800, 25200}

noncomputable def localA (b : ℝ) : ℝ :=
  (50400^2 * (if b = 32 then 1 else if b = 40 then -3 else if b = 48 then 3 else -1)
    * b^2) / (6 * 8^3 * (4 * 32 + 6 * 8))

noncomputable def wideA (b : ℝ) : ℝ :=
  (if b = 8400 then 1/2 else if b = 16800 then -4 else 9/2) /
    (1 - 25 * 8400^2 / 50400^2)

theorem local_tolerance (d : ℕ) :
    tolerance localWidths localA d =
      (1 / (2 * 10^16) + 1 / (2 * 10^d)) * (820260000 / 11) := by
  unfold tolerance
  congr 1
  norm_num [localWidths, localA, Finset.sum_insert, abs_eq_max_neg, max_def]

theorem wide_tolerance (d : ℕ) :
    tolerance wideWidths wideA d =
      (1 / (2 * 10^16) + 1 / (2 * 10^d)) * (324 / 11) := by
  unfold tolerance
  congr 1
  norm_num [wideWidths, wideA, Finset.sum_insert, abs_eq_max_neg, max_def]

/-- At the reported local widths, the gap condition implies the exact identity
    used in the certificate. The pair weights include normalization by n. -/
theorem local_identity {P : Type} [Fintype P]
    (u v c : P → ℝ) (Q : ℝ → ℝ)
    (gap : ∀ i, ¬ (32 < max (u i) (v i) ∧ max (u i) (v i) < 56))
    (hq : ∀ z ∈ localWidths,
      Q z = ∑ i, c i * (max (1 - u i / z) 0 * max (1 - v i / z) 0 - z^2 / 50400^2)) :
    (∑ z ∈ localWidths, localA z * Q z) = ∑ i, c i := by
  have h := GapDesign.recover u v c 32 8 50400 Q (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at gap ⊢; exact gap)
    (fun z hz => hq z (by norm_num [localWidths] at hz ⊢; exact hz))
  rw [← h]
  norm_num [localWidths, localA, Finset.sum_insert]
  ring

/-- At the reported wide widths, complete pair coverage suffices. -/
theorem wide_identity {P : Type} [Fintype P]
    (u v c : P → ℝ) (Q : ℝ → ℝ)
    (hd : ∀ i, 0 ≤ u i ∧ 0 ≤ v i) (covered : ∀ i, max (u i) (v i) ≤ 8400)
    (hq : ∀ z ∈ wideWidths,
      Q z = ∑ i, c i * (max (1 - u i / z) 0 * max (1 - v i / z) 0 - z^2 / 50400^2)) :
    (∑ z ∈ wideWidths, wideA z * Q z) = ∑ i, c i := by
  have h := FlatTop.signedTail u v c 8400 (50400^2) Q
    (by norm_num) (by norm_num) (by norm_num) hd
    (fun z hz => by
      rw [hq z (by norm_num [wideWidths] at hz ⊢; exact hz)]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have noTail :
      (univ.filter (fun i => 8400 < max (u i) (v i))) = ∅ := by
    ext i
    simp [max_le_iff.mp (covered i)]
  rw [noTail, sum_empty, zero_div, abs_nonpos_iff, sub_eq_zero] at h
  rw [← h]
  norm_num [wideWidths, wideA, Finset.sum_insert]
  ring


/-- The nearest decimal cell, allowing either tie convention, gives the
    per-coordinate tolerance. The premise states membership in that cell. -/
theorem nearest_cell (d : ℕ) (x : ℝ) (k : ℤ)
    (lo : (k : ℝ) - 1/2 ≤ 10^d * x)
    (hi : 10^d * x ≤ (k : ℝ) + 1/2) :
    |(k : ℝ) / 10^d - x| ≤ 1 / (2 * 10^d) := by
  have hd : (0 : ℝ) < 10^d := pow_pos (by norm_num) d
  have hh : |(k : ℝ) - 10^d * x| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
  have ee : (k : ℝ) / 10^d - x = ((k : ℝ) - 10^d * x) / 10^d := by
    rw [sub_div, mul_div_cancel_left₀ _ hd.ne']
  rw [ee, abs_div, abs_of_pos hd]
  exact (div_le_div_of_nonneg_right hh hd.le).trans_eq (by ring)

/-- Combined result for either exact wage design. Nonnegative w t r is site r's
    fraction of national weight at log wages up to threshold t. Thus each ordered
    pair weight is w t r * w t s. The only assumed quadratic measurements are
    those at the chosen widths. Neither the intermediate design nor any
    population coverage assertion is included. -/
theorem released_quantile {I R : Type} [Preorder I] [Fintype R]
    (w : I → R → ℝ) (u v : R × R → ℝ) (s : Finset ℝ) (a : ℝ → ℝ)
    (q middle final : I → ℝ → ℝ) (p : ℝ) (i : I) (d : ℕ)
    (hw : ∀ t r, 0 ≤ w t r) (hp : 0 ≤ p)
    (hd : ∀ j, 0 ≤ u j ∧ 0 ≤ v j)
    (design :
      (s = localWidths ∧ a = localA ∧
        ∀ j, ¬ (32 < max (u j) (v j) ∧ max (u j) (v j) < 56)) ∨
      (s = wideWidths ∧ a = wideA ∧ ∀ j, max (u j) (v j) ≤ 8400))
    (hq : ∀ t, ∀ b ∈ s,
      q t b = ∑ j : R × R, (w t j.1 * w t j.2) *
        (max (1 - u j / b) 0 * max (1 - v j / b) 0 - b^2 / 50400^2))
    (h1 : ∀ t b, b ∈ s → |middle t b - q t b| ≤ 1 / (2 * 10^16))
    (h2 : ∀ t b, b ∈ s → |final t b - middle t b| ≤ 1 / (2 * 10^d))
    (hl : First (fun t => (∑ b ∈ s, a b * final t b) - tolerance s a d) (p^2) i)
    (hu : First (fun t => (∑ b ∈ s, a b * final t b) + tolerance s a d) (p^2) i) :
    First (fun t => ∑ r, w t r) p i := by
  refine quantile_certificate s a _ q middle final p i d
    (fun t => sum_nonneg (fun r _ => hw t r)) hp ?_ h1 h2 hl hu
  intro t
  have pair_sum :
      (∑ j : R × R, w t j.1 * w t j.2) = (∑ r, w t r)^2 := by
    rw [Fintype.sum_prod_type, pow_two, sum_mul_sum]
  rw [← pair_sum]
  rcases design with ⟨rfl, rfl, gap⟩ | ⟨rfl, rfl, covered⟩
  · exact local_identity u v (fun j => w t j.1 * w t j.2) (q t) gap (hq t)
  · exact wide_identity u v (fun j => w t j.1 * w t j.2) (q t) hd covered (hq t)

end WageBridge
