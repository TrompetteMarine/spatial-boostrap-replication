import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset
namespace GapDesign

/-- An empty open gap makes every pair either active or inactive throughout
the closed interval. At either endpoint the formula still applies. -/
theorem overlap (u v b h z : ℝ) (lo : b ≤ z) (hi : z ≤ b+3*h)
    (gap : ¬ (b < max u v ∧ max u v < b+3*h)) :
    max (z-u) 0 * max (z-v) 0 =
      if max u v ≤ b then (z-u)*(z-v) else 0 := by
  by_cases near : max u v ≤ b
  · obtain ⟨hu,hv⟩ := max_le_iff.mp near
    rw [if_pos near, max_eq_left (sub_nonneg.mpr (hu.trans lo)),
        max_eq_left (sub_nonneg.mpr (hv.trans lo))]
  · have far : b+3*h ≤ max u v :=
      le_of_not_gt (fun hm => gap ⟨lt_of_not_ge near,hm⟩)
    rw [if_neg near]
    rcases le_max_iff.mp (hi.trans far) with hu | hv
    · rw [max_eq_right (sub_nonpos.mpr hu), zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr hv), mul_zero]

/-- Multiplying a positive-width kernel entry by the area gives an overlap
area with a quartic centring correction. -/
theorem scaled (u v z H : ℝ) (hz : 0 < z) :
    z^2*(max (1-u/z) 0 * max (1-v/z) 0 - z^2/H^2) =
      max (z-u) 0 * max (z-v) 0 - z^4/H^2 := by
  have axis (x : ℝ) : z * max (1-x/z) 0 = max (z-x) 0 := by
    rw [mul_max_of_nonneg _ _ hz.le, mul_sub, mul_one, mul_div_cancel₀ _ hz.ne', mul_zero]
  rw [← axis u, ← axis v]
  ring

/-- The weights may be signed. For a realised field use all ordered pairs
and weights X_i X_j / n. Only the four stated readings are assumed. -/
theorem profile {I : Type} [Fintype I] (u v c : I → ℝ) (b h H : ℝ) (Q : ℝ → ℝ)
    (hb : 0 < b) (hh : 0 < h)
    (gap : ∀ i, ¬ (b < max (u i) (v i) ∧ max (u i) (v i) < b+3*h))
    (hq : ∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h →
      Q z = ∑ i, c i * (max (1-u i/z) 0 * max (1-v i/z) 0 - z^2/H^2)) :
    ∃ A B D : ℝ, ∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h →
      z^2*Q z = A + B*z + D*z^2 - (∑ i, c i)*z^4/H^2 := by
  let w (i : I) := if max (u i) (v i) ≤ b then c i else 0
  refine ⟨∑ i, w i * u i * v i, ∑ i, -w i * (u i + v i), ∑ i, w i, ?_⟩
  intro z hz
  have ends : b ≤ z ∧ z ≤ b+3*h := by
    rcases hz with e|e|e|e <;> constructor <;> linarith
  have divsum : (∑ i, c i * z^4)/H^2 = ∑ i, c i * z^4/H^2 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [hq z hz, mul_sum, sum_mul, sum_mul, sum_mul, divsum,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (z^2) (c i), scaled (u i) (v i) z H (hb.trans_le ends.1),
      overlap _ _ b h z ends.1 ends.2 (gap i)]
  dsimp only [w]
  split <;> ring

/-- This third difference eliminates the quadratic nuisance polynomial. -/
theorem contrast (A B D W b h H : ℝ) (F : ℝ → ℝ) (hH : H ≠ 0)
    (hf : ∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h →
      F z = A + B*z + D*z^2 - W*z^4/H^2) :
    H^2*(F b - 3*F (b+h) + 3*F (b+2*h) - F (b+3*h)) =
      6*h^3*(4*b+6*h)*W := by
  rw [hf _ (.inl rfl), hf _ (.inr (.inl rfl)), hf _ (.inr (.inr (.inl rfl))),
      hf _ (.inr (.inr (.inr rfl)))]
  field_simp [hH]
  ring

/-- Four-width recovery under the open-gap condition. The upper endpoint
within half the torus side implies H is strictly positive. -/
theorem recover {I : Type} [Fintype I] (u v c : I → ℝ) (b h H : ℝ) (Q : ℝ → ℝ)
    (hb : 0 < b) (hh : 0 < h) (bound : b+3*h ≤ H/2)
    (gap : ∀ i, ¬ (b < max (u i) (v i) ∧ max (u i) (v i) < b+3*h))
    (hq : ∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h →
      Q z = ∑ i, c i * (max (1-u i/z) 0 * max (1-v i/z) 0 - z^2/H^2)) :
    H^2*(b^2*Q b - 3*((b+h)^2*Q (b+h)) + 3*((b+2*h)^2*Q (b+2*h)) -
      (b+3*h)^2*Q (b+3*h))/(6*h^3*(4*b+6*h)) = ∑ i, c i := by
  obtain ⟨A,B,D,hf⟩ := profile u v c b h H Q hb hh gap hq
  have hp : 0 < H := by linarith
  have denom : 0 < 6*h^3*(4*b+6*h) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hh 3)) (by linarith)
  have he := contrast A B D (∑ i, c i) b h H (fun z => z^2*Q z) hp.ne' hf
  dsimp only at he
  rw [he, mul_div_cancel_left₀ _ denom.ne']

/-- The perturbation budget is on the scaled readings F, not on Q itself. -/
theorem perturb (b h H W δ : ℝ) (F G : ℝ → ℝ) (hb : 0 < b) (hh : 0 < h) (_hd : 0 ≤ δ)
    (hw : H^2*(F b - 3*F (b+h) + 3*F (b+2*h) - F (b+3*h))/(6*h^3*(4*b+6*h)) = W)
    (he : ∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h → |G z - F z| ≤ δ) :
    |H^2*(G b - 3*G (b+h) + 3*G (b+2*h) - G (b+3*h))/(6*h^3*(4*b+6*h)) - W| ≤
      8*δ*H^2/(6*h^3*(4*b+6*h)) := by
  have denom : 0 < 6*h^3*(4*b+6*h) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hh 3)) (by linarith)
  rw [← hw, ← sub_div, ← mul_sub, abs_div, abs_of_pos denom, abs_mul,
      abs_of_nonneg (sq_nonneg H), mul_comm (8*δ)]
  apply div_le_div_of_nonneg_right _ denom.le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg H)
  have h₀ := abs_le.mp (he _ (.inl rfl))
  have h₁ := abs_le.mp (he _ (.inr (.inl rfl)))
  have h₂ := abs_le.mp (he _ (.inr (.inr (.inl rfl))))
  have h₃ := abs_le.mp (he _ (.inr (.inr (.inr rfl))))
  rw [abs_le]
  constructor <;> linarith

end GapDesign
