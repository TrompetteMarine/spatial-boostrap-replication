import NetworkShare

namespace NetworkShare

theorem expect_pointwise (r x y : ℝ) :
    ((1-r)*y - r*x)^2 = (1-r)*y^2 + r*x^2 - r*(1-r)*(x+y)^2 := by
  exact pointwise r x y

theorem expect_fieller_quadratic (r d i u v t2 z : ℝ) :
    ((1-r)*i - r*d)^2 - z^2 * ((1-r)*v^2 + r*u^2 - r*(1-r)*t2) =
      ((i+d)^2 - z^2*t2)*r^2 +
      (-2*i*(i+d) - z^2*(u^2-v^2-t2))*r + (i^2-z^2*v^2) := by
  exact fieller_quadratic r d i u v t2 z

theorem expect_worst_minus_recovered (r u v t2 : ℝ) :
    ((1-r)*v+r*u)^2 - ((1-r)*v^2 + r*u^2 - r*(1-r)*t2) =
      r*(1-r)*(t2-(v-u)^2) := by
  exact worst_minus_recovered r u v t2

theorem expect_recovered_le_worst {r u v t2 : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : (v-u)^2 ≤ t2) :
    (1-r)*v^2 + r*u^2 - r*(1-r)*t2 ≤ ((1-r)*v+r*u)^2 := by
  exact recovered_le_worst hr hr' ht

theorem expect_month_1992 {d i u v w : ℝ}
    (hd : 0.895 ≤ d ∧ d ≤ 0.905) (hi : 3.455 ≤ i ∧ i ≤ 3.465)
    (hu : 0.265 ≤ u ∧ u ≤ 0.275) (hv : 0.775 ≤ v ∧ v ≤ 0.785)
    (hw : 0.985 ≤ w ∧ w ≤ 0.995) :
    0 < (1-0.70)*i - 0.70*d ∧
    0 < (1-0.70)*v^2 + 0.70*u^2 - 0.70*(1-0.70)*w^2 ∧
    1.96^2 * ((1-0.70)*v^2 + 0.70*u^2 - 0.70*(1-0.70)*w^2) <
      ((1-0.70)*i - 0.70*d)^2 ∧
    ((1-0.70)*i - 0.70*d)^2 <
      1.96^2 * ((1-0.70)*v^2 + 0.70*u^2 - 0.70*(1-0.70)*(u^2+v^2)) := by
  exact month_1992 hd hi hu hv hw

theorem expect_month_1997 {d i u v w : ℝ}
    (hd : 1.935 ≤ d ∧ d ≤ 1.945) (hi : 2.225 ≤ i ∧ i ≤ 2.235)
    (hu : 0.445 ≤ u ∧ u ≤ 0.455) (hv : 0.715 ≤ v ∧ v ≤ 0.725)
    (hw : 1.085 ≤ w ∧ w ≤ 1.095) :
    (1-0.70)*i - 0.70*d < 0 ∧
    0 < (1-0.70)*v^2 + 0.70*u^2 - 0.70*(1-0.70)*w^2 ∧
    1.96^2 * ((1-0.70)*v^2 + 0.70*u^2 - 0.70*(1-0.70)*w^2) <
      ((1-0.70)*i - 0.70*d)^2 ∧
    ((1-0.70)*i - 0.70*d)^2 <
      1.96^2 * ((1-0.70)*v^2 + 0.70*u^2 - 0.70*(1-0.70)*(u^2+v^2)) := by
  exact month_1997 hd hi hu hv hw

end NetworkShare
