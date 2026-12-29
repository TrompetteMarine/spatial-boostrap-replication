import Boundary18
namespace Boundary18
theorem expect_gain (y z M A p c : ℝ) (hy : 0 ≤ y) (hz : 0 < z)
    (hzM : z ≤ M) (hA : 0 ≤ A) (hp : 0 ≤ p) (hcal : p*A = c) (hsmall : A*y < 1) :
    1 - p * min 1 (M*A*y/z) ≤ max (1-c*y) 0 := by
  exact gain y z M A p c hy hz hzM hA hp hcal hsmall
theorem expect_cost (s w D : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hd : 0 ≤ D) :
    4*w*min 1 (D*s/w) ≤ 4*D*s := by
  exact cost s w D hs hw hd
theorem expect_inclusion (x : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hx : 0 ≤ x) (h1 : x ≤ 1) : x ≤ 1-(1-x)^k := by
  exact inclusion x k hk hx h1
theorem expect_truncate (a b c u p : ℝ) (ha : a ≤ 1/4) (hc : c ≤ 1/4)
    (hb : b ≤ u*p) (he : a+b+c = 1) (hu : 0 < u) : 1/(2*u) ≤ p := by
  exact truncate a b c u p ha hc hb he hu
end Boundary18
