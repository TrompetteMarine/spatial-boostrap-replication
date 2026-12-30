import Release21

namespace Release21

theorem expect_mixture (p a b : ℝ) :
    let v := fun q : ℝ =>
      (1-q)/2*a^2 + (1-q)/2*b^2 + q*(a+b)^2 -
        ((1-q)/2*a + (1-q)/2*b + q*(a+b))^2
    v p = (1-p)*v 0 + p*(1-p)*(a+b)^2/4 := by
  exact mixture p a b

theorem expect_recover (p a b : ℝ) (hp : 0 < p) (hq : p < 1) :
    let v := fun q : ℝ =>
      (1-q)/2*a^2 + (1-q)/2*b^2 + q*(a+b)^2 -
        ((1-q)/2*a + (1-q)/2*b + q*(a+b))^2
    4*(v p - (1-p)*v 0)/(p*(1-p)) = (a+b)^2 := by
  exact recover p a b hp hq

theorem expect_residual (n r s t : ℝ) (hn : 0 < n) (hr : 1 < r) :
    s^2/n - r^2/(n*(r-1))*(t/r - (s/r)^2) = r*(s^2-t)/(n*(r-1)) := by
  exact residual n r s t hn hr

theorem expect_links (x y z : ℝ) :
    (x+y+z)^2/3 = 3/2*((x+y-z)^2/3 + (x-y-z)^2/3) -
      2*(((x-(x+y+z)/3)^2 + (y-(x+y+z)/3)^2 + (z-(x+y+z)/3)^2)/2) + 2*x*z := by
  exact links x y z

end Release21
