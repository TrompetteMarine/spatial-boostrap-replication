import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Finance19

/-- Two conditional variances determine the squared equal-weight move. -/
theorem reconstruct (x y : ℝ) :
    (9/2 : ℝ) * ((x^2 + y^2 + (x+y)^2)/3 - ((x+y+(x+y))/3)^2)
    - 3 * ((x^2 + y^2)/2 - ((x+y)/2)^2) = ((x+y)/2)^2 := by
  ring

/-- Removing or including one site with equal probabilities loses its sign. -/
theorem separate (x y : ℝ) :
    (y^2 + (x+y)^2)/2 - ((y+(x+y))/2)^2 = x^2/4 := by
  ring

/-- Split the pooled variance into the total and the contrast. -/
theorem pooled (x y : ℝ) :
    (x^2 + y^2 + (x+y)^2)/3 - ((x+y+(x+y))/3)^2 =
       (x+y)^2/18 + (x-y)^2/6 := by
  ring

end Finance19
