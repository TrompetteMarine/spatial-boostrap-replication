import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Boundary18

/-- The ceiling on a favourable positive value gives the desired linear gain. -/
theorem gain (y z M A p c : ℝ) (hy : 0 ≤ y) (hz : 0 < z)
    (hzM : z ≤ M) (hA : 0 ≤ A) (hp : 0 ≤ p) (hcal : p*A = c) (hsmall : A*y < 1) :
    1 - p * min 1 (M*A*y/z) ≤ max (1-c*y) 0 := by
  have cap : A*y ≤ min 1 (M*A*y/z) := by
    refine le_min hsmall.le ((le_div_iff₀ hz).mpr ?_)
    calc
      A*y*z = z*(A*y) := mul_comm _ _
      _ ≤ M*(A*y) := mul_le_mul_of_nonneg_right hzM (mul_nonneg hA hy)
      _ = M*A*y := (mul_assoc _ _ _).symm
  have hgain : c*y ≤ p * min 1 (M*A*y/z) := by
    rw [← hcal, mul_assoc]
    exact mul_le_mul_of_nonneg_left cap hp
  exact (sub_le_sub_left hgain 1).trans (le_max_left _ _)

/-- The expected contribution of a single candidate is bounded after truncation. -/
theorem cost (s w D : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hd : 0 ≤ D) :
    4*w*min 1 (D*s/w) ≤ 4*D*s := by
  have hmin : 0 ≤ min 1 (D*s/w) :=
    le_min zero_le_one (div_nonneg (mul_nonneg hd hs) hw.le)
  calc
    _ ≤ 4*w*(D*s/w) :=
      mul_le_mul le_rfl (min_le_right _ _) hmin (mul_nonneg (by norm_num) hw.le)
    _ = 4*D*s := by field_simp; ring

/-- At least one of a positive number of independent trials succeeds
with probability at least the single-trial probability. -/
theorem inclusion (x : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hx : 0 ≤ x) (h1 : x ≤ 1) : x ≤ 1-(1-x)^k := by
  have hold := pow_le_pow_of_le_one (sub_nonneg.mpr h1) (sub_le_self 1 hx) hk
  rw [pow_one] at hold
  linarith only [hold]

/-- Removing at most one quarter of the mass at each end leaves half. -/
theorem truncate (a b c u p : ℝ) (ha : a ≤ 1/4) (hc : c ≤ 1/4)
    (hb : b ≤ u*p) (he : a+b+c = 1) (hu : 0 < u) : 1/(2*u) ≤ p := by
  apply (div_le_iff₀ (mul_pos (by norm_num) hu)).mpr
  linarith only [ha, hc, hb, he]

end Boundary18
