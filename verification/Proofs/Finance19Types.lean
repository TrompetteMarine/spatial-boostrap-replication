import Finance19

namespace Finance19

theorem expect_reconstruct (x y : ℝ) :
    (9/2 : ℝ)*((x^2+y^2+(x+y)^2)/3 - ((x+y+(x+y))/3)^2)
      - 3*((x^2+y^2)/2 - ((x+y)/2)^2) = ((x+y)/2)^2 := by
  exact reconstruct x y

theorem expect_separate (x y : ℝ) :
    (y^2+(x+y)^2)/2 - ((y+(x+y))/2)^2 = x^2/4 := by
  exact separate x y

theorem expect_pooled (x y : ℝ) :
    (x^2+y^2+(x+y)^2)/3 - ((x+y+(x+y))/3)^2 =
      (x+y)^2/18 + (x-y)^2/6 := by
  exact pooled x y

end Finance19
