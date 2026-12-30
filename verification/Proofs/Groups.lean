import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Groups

/-- s is the sum of the r group totals and t is the sum of their squares. -/
theorem residual (n r s t : ℝ) (hn : 0 < n) (hr : 1 < r) :
    s^2/n - r^2/(n*(r-1)) * (t/r - (s/r)^2) = r*(s^2-t)/(n*(r-1)) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  field_simp [hn.ne', hr0.ne', (sub_pos.mpr hr).ne']
  ring

/-- The two overlapping partitions and the singleton partition leave the residual 2xz. -/
theorem links (x y z : ℝ) :
    let m := (x+y+z)/3
    let t12 := (x+y-z)^2/3
    let t23 := (x-y-z)^2/3
    let singles := ((x-m)^2 + (y-m)^2 + (z-m)^2)/2
    (x+y+z)^2/3 = 3/2 * (t12+t23) - 2*singles + 2*x*z := by
  dsimp
  ring

end Groups
