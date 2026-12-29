import Select19
open scoped BigOperators
namespace Select19
theorem expect_conditional {I : Type} [Fintype I] (wt prob : I → ℝ) (good : I)
  (y w upper A mass c : ℝ)
  (pos : ∀ j, 0 ≤ wt j) (cover : ∀ j, 0 ≤ prob j)
  (big : mass ≤ wt good) (hy : 0 ≤ y) (hw : 0 < w)
  (cap : w ≤ upper) (ha : 0 ≤ A) (hm : 0 ≤ mass)
  (cal : mass*A = c) (small : A*y < 1)
  (lower : min 1 (upper*A*y/w) ≤ prob good) :
  1 - (∑ j, wt j * prob j) ≤ max (1-c*y) 0 := by
  exact conditional wt prob good y w upper A mass c pos cover big hy hw cap ha hm cal small lower
end Select19
