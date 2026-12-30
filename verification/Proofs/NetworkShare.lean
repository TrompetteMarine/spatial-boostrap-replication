import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Boston Fed 17–15, Tables 2 and 3, Panel B.  Positive d and i denote
   magnitudes of falls in returns.  Lean reads finite decimals exactly.
   These algebraic checks assume the reported inputs and common resampling.
   They make no claim about the calibration of the normal approximation. -/
namespace NetworkShare

noncomputable def contrast (r d i : ℝ) : ℝ := (1-r)*i - r*d

-- u and v are component standard errors. t2 denotes the variance of the total.
noncomputable def variance (r u v t2 : ℝ) : ℝ := (1-r)*v^2 + r*u^2 - r*(1-r)*t2

theorem pointwise (r x y : ℝ) :
    (contrast r x y)^2 = variance r x y ((x+y)^2) := by
  unfold contrast variance
  ring

theorem fieller_quadratic (r d i u v t2 z : ℝ) :
    (contrast r d i)^2 - z^2 * variance r u v t2 =
    ((i+d)^2 - z^2*t2)*r^2 +
    (-2*i*(i+d) - z^2*(u^2-v^2-t2))*r + (i^2-z^2*v^2) := by
  unfold contrast variance
  ring

-- The first term is the contrast variance at correlation −1.
theorem worst_minus_recovered (r u v t2 : ℝ) :
    ((1-r)*v+r*u)^2 - variance r u v t2 =
      r*(1-r)*(t2-(v-u)^2) := by
  unfold variance
  ring

theorem recovered_le_worst {r u v t2 : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : (v-u)^2 ≤ t2) :
    variance r u v t2 ≤ ((1-r)*v+r*u)^2 := by
  apply sub_nonneg.mp
  rw [worst_minus_recovered]
  exact mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (sub_nonneg.mpr ht)

private theorem square_bounds {x a b : ℝ} (ha : 0 ≤ a) (h : a ≤ x ∧ x ≤ b) :
    a^2 ≤ x^2 ∧ x^2 ≤ b^2 := by
  rcases h with ⟨hl,hu⟩
  constructor <;> nlinarith

-- In both columns, every point in the rounding box excludes 70% with the
-- recovered variance and includes it with the zero-covariance variance.
-- The boxes even allow component sums outside the reported total's bin.
theorem month_1992 {d i u v w : ℝ}
    (hd : 0.895 ≤ d ∧ d ≤ 0.905) (hi : 3.455 ≤ i ∧ i ≤ 3.465)
    (hu : 0.265 ≤ u ∧ u ≤ 0.275) (hv : 0.775 ≤ v ∧ v ≤ 0.785)
    (hw : 0.985 ≤ w ∧ w ≤ 0.995) :
    0 < contrast 0.70 d i ∧
    0 < variance 0.70 u v (w^2) ∧
    1.96^2 * variance 0.70 u v (w^2) < (contrast 0.70 d i)^2 ∧
    (contrast 0.70 d i)^2 < 1.96^2 * variance 0.70 u v (u^2+v^2) := by
  have hc : 0.403 ≤ contrast 0.70 d i ∧ contrast 0.70 d i ≤ 0.413 := by
    unfold contrast
    constructor <;> linarith
  have hc2 := square_bounds (by norm_num) hc
  have hu2 := square_bounds (by norm_num) hu
  have hv2 := square_bounds (by norm_num) hv
  have hw2 := square_bounds (by norm_num) hw
  unfold variance
  refine ⟨by linarith only [hc], ?_, ?_, ?_⟩ <;> linarith only [hc2,hu2,hv2,hw2]

theorem month_1997 {d i u v w : ℝ}
    (hd : 1.935 ≤ d ∧ d ≤ 1.945) (hi : 2.225 ≤ i ∧ i ≤ 2.235)
    (hu : 0.445 ≤ u ∧ u ≤ 0.455) (hv : 0.715 ≤ v ∧ v ≤ 0.725)
    (hw : 1.085 ≤ w ∧ w ≤ 1.095) :
    contrast 0.70 d i < 0 ∧
    0 < variance 0.70 u v (w^2) ∧
    1.96^2 * variance 0.70 u v (w^2) < (contrast 0.70 d i)^2 ∧
    (contrast 0.70 d i)^2 < 1.96^2 * variance 0.70 u v (u^2+v^2) := by
  have hc : 0.684 ≤ -contrast 0.70 d i ∧ -contrast 0.70 d i ≤ 0.694 := by
    unfold contrast
    constructor <;> linarith
  have hc2 := square_bounds (by norm_num) hc
  rw [neg_sq] at hc2
  have hu2 := square_bounds (by norm_num) hu
  have hv2 := square_bounds (by norm_num) hv
  have hw2 := square_bounds (by norm_num) hw
  unfold variance
  refine ⟨by linarith only [hc], ?_, ?_, ?_⟩ <;> linarith only [hc2,hu2,hv2,hw2]

#print axioms pointwise
#print axioms fieller_quadratic
#print axioms worst_minus_recovered
#print axioms recovered_le_worst
#print axioms month_1992
#print axioms month_1997

end NetworkShare
