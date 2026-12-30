import Groups

namespace Groups

theorem expect_residual (n r s t : ℝ) (hn : 0 < n) (hr : 1 < r) :
    s^2/n - r^2/(n*(r-1))*(t/r - (s/r)^2) = r*(s^2-t)/(n*(r-1)) := by
  exact residual n r s t hn hr

theorem expect_links (x y z : ℝ) :
    (x+y+z)^2/3 = 3/2*((x+y-z)^2/3 + (x-y-z)^2/3) -
      2*(((x-(x+y+z)/3)^2 + (y-(x+y+z)/3)^2 + (z-(x+y+z)/3)^2)/2) + 2*x*z := by
  exact links x y z

end Groups
