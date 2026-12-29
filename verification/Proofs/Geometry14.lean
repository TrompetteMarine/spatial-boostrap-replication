import Kernel
import RateBridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Rank

/-! Theorem 1. Operator and Frobenius bounds for the actual three-width
matrix, its residual, and arbitrary normed matrix covariance blocks. -/
open Finset
namespace Geometry14

private theorem opBound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (M : ℝ) (hm : 0 ≤ M) (hs : ∀ i j, A i j = A j i)
    (hr : ∀ i, ∑ j, |A i j| ≤ M) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  change ∑ i, (∑ j, A i j * x j)^2 ≤ M^2 * ∑ j, (x j)^2
  have hh (i : I) : (∑ j, A i j * x j)^2 ≤ M * ∑ j, |A i j| * (x j)^2 := by
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (f := fun j => |A i j|) (g := fun j => |A i j| * (x j)^2)
      (fun j _ => abs_nonneg _) (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun j _ => ?_)) (mul_le_mul_of_nonneg_right (hr i)
        (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
  calc
    _ ≤ ∑ i, M * ∑ j, |A i j| * (x j)^2 := sum_le_sum fun i _ => hh i
    _ = M * ∑ j, (∑ i, |A j i|) * (x j)^2 := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      exact sum_congr rfl (fun i _ => by rw [hs i j])
    _ ≤ M * ∑ j, M * (x j)^2 := mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j) (sq_nonneg _)) hm
    _ = _ := by rw [← mul_sum, ← mul_assoc, sq]

private theorem frobBound {I : Type} [Fintype I] (A : Matrix I I ℝ)
    (M b : ℝ) (hb : 0 ≤ b) (ha : ∀ i j, |A i j| ≤ b)
    (hr : ∀ i, ∑ j, |A i j| ≤ M) :
    ∑ i, ∑ j, (A i j)^2 ≤ (Fintype.card I : ℝ) * (b*M) := by
  calc
    _ ≤ ∑ _ : I, b*M := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ j, b * |A i j| := sum_le_sum fun j _ => by
          simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg (A i j))
        _ ≤ b*M := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hr i) hb
    _ = _ := by simp

private theorem outside (u v s : ℝ) (hs : 0 < s) (h : 3*s < max u v) :
    FlatTop.flat (u/s) (v/s) = 0 := by
  have hx : 3 < max (u/s) (v/s) := by
    simpa only [lt_max_iff, lt_div_iff₀ hs] using h
  have ht (w : ℝ) (hw : 0 < w) (hb : w ≤ 3) : FlatTop.tent (u/s) (v/s) w = 0 := by
    unfold FlatTop.tent
    rcases lt_max_iff.mp (hb.trans_lt hx) with hu|hv
    · have hp := (one_lt_div hw).mpr hu
      rw [max_eq_right (sub_nonpos.mpr hp.le), zero_mul]
    · have hp := (one_lt_div hw).mpr hv
      rw [max_eq_right (sub_nonpos.mpr hp.le), mul_zero]
  unfold FlatTop.flat
  rw [ht 1 (by norm_num) (by norm_num), ht 2 (by norm_num) (by norm_num),
    ht 3 (by norm_num) le_rfl]
  ring

private theorem scales (H s : ℝ) (hs : 0 < s) (h : 3*s ≤ H/2) :
    0 < H^2 ∧ 0 ≤ 25*s^2/H^2 ∧ 25*s^2/H^2 ≤ 25/36 := by
  have hH : 0 < H := by linarith
  have hh : 0 < H^2 := by positivity
  refine ⟨hh, by positivity, (div_le_iff₀ hh).mpr ?_⟩
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 6*s) (by linarith : 6*s ≤ H) 2
  linarith

noncomputable def target {I : Type} [Fintype I] (u v : I → I → ℝ) (H s : ℝ) :
    Matrix I I ℝ :=
  let n := (Fintype.card I : ℝ)
  let K := fun (b : ℝ) i j => (FlatTop.tent (u i j) (v i j) b - b^2/H^2)/n
  Matrix.of fun i j =>
    (K s i j/2 - 4*K (2*s) i j + 9*K (3*s) i j/2)/(1-25*s^2/H^2)

private theorem centered {I : Type} [Fintype I] (u v : I → I → ℝ)
    (H s : ℝ) (hs : 0 < s) (hH : 0 < H^2) (i j : I) :
    target u v H s i j =
      ((FlatTop.flat (u i j/s) (v i j/s)-25*s^2/H^2)/(1-25*s^2/H^2))/Fintype.card I := by
  dsimp only [target, Matrix.of_apply]
  rw [← FlatTop.centeredIdentity (u i j) (v i j) s (H^2) hs hH]
  ring


private theorem envelopes {I : Type} [Fintype I] [Nonempty I]
    (u v : I → I → ℝ) (H s : ℝ) (hs : 0 < s) (h : 3*s ≤ H/2)
    (huv : ∀ i j, 0 ≤ u i j ∧ 0 ≤ v i j) (i j : I) :
    let n := (Fintype.card I : ℝ)
    let w := 25*s^2/H^2
    let G := target u v H s
    |G i j| ≤ 9/n ∧
    |G i j| ≤ ((if max (u i j) (v i j) ≤ 3*s then 6 else 0)+4*w)/n ∧
    |1/n - G i j| ≤ 4/n ∧
    |1/n - G i j| ≤ ((if s < max (u i j) (v i j) then 1 else 0)/n)/(1-w) := by
  obtain ⟨hH,hw,hu⟩ := scales H s hs h
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < 1-25*s^2/H^2 := by linarith
  have hp := div_nonneg (huv i j).1 hs.le
  have hq := div_nonneg (huv i j).2 hs.le
  obtain ⟨ha,hb⟩ := FlatTop.globalBounds _ _ hp hq
  have h₀ := FlatTop.normalizedBias _ _ _ hp hq hw (show 25*s^2/H^2 < 1 by linarith)
  have he : 1 < max (u i j/s) (v i j/s) ↔ s < max (u i j) (v i j) := by
    simp only [lt_max_iff, lt_div_iff₀ hs, one_mul]
  simp only [he] at h₀
  dsimp only
  rw [centered u v H s hs hH i j, abs_div, abs_of_pos hn, ← sub_div, abs_div _ (Fintype.card I : ℝ),
    abs_of_pos hn, abs_sub_comm]
  refine ⟨div_le_div_of_nonneg_right ?_ hn.le, div_le_div_of_nonneg_right ?_ hn.le,
    div_le_div_of_nonneg_right ?_ hn.le, ?_⟩
  · rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> linarith
  · rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    by_cases hnear : max (u i j) (v i j) ≤ 3*s
    · rw [if_pos hnear]
      have hlt : 0 ≤ 4*(25*s^2/H^2)*(1-25*s^2/H^2) := by positivity
      rw [add_mul, abs_le]
      constructor <;> linarith
    · rw [if_neg hnear, outside (u i j) (v i j) s hs (lt_of_not_ge hnear),
        zero_sub, abs_neg, abs_of_nonneg hw, zero_add]
      have hh := mul_le_mul_of_nonneg_left hu hw
      linarith
  · apply h₀.trans
    rw [div_le_iff₀ hd]
    split <;> linarith
  · rw [div_right_comm _ (Fintype.card I : ℝ) (1-25*s^2/H^2)]
    exact div_le_div_of_nonneg_right h₀ hn.le

private theorem targetRows {I : Type} [Fintype I] [Nonempty I]
    (u v : I → I → ℝ) (H s L₀ L₁ : ℝ)
    (hs : 0 < s) (h : 3*s ≤ H/2)
    (hd : ∀ i j, 0 ≤ u i j ∧ 0 ≤ v i j)
    (hH : (Fintype.card I : ℝ) ≤ L₁ * H^2)
    (hc : ∀ i, ((univ.filter (fun j => max (u i j) (v i j) ≤ 3*s)).card : ℝ) ≤ L₀*s^2)
    (i : I) :
    ∑ j, |target u v H s i j| ≤ (6*L₀+100*L₁)*s^2/(Fintype.card I : ℝ) := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := (scales H s hs h).1
  let w := 25*s^2/H^2
  have hw : 0 ≤ 4*w := by unfold w; positivity
  have ha := mul_le_mul_of_nonneg_right hH hw
  have he : L₁*H^2*(4*w) = 100*L₁*s^2 := by
    unfold w
    field_simp [hh.ne']
    ring
  rw [he] at ha
  have hb := hc i
  calc
    _ ≤ ∑ j, ((if max (u i j) (v i j) ≤ 3*s then 6 else 0)+4*w)/(Fintype.card I : ℝ) :=
      sum_le_sum fun j _ => (envelopes u v H s hs h hd i j).2.1
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
        nsmul_eq_mul, nsmul_eq_mul]
      apply div_le_div_of_nonneg_right _ hn.le
      linarith


/-- The nonasymptotic bounds uniform over every arrangement satisfying
the stated local count bound, including repeated site coordinates. -/
theorem windowNorms {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (u v : I → I → ℝ) (H s L₀ L₁ : ℝ)
    (hs : 0 < s) (h : 3*s ≤ H/2) (hl : 0 ≤ L₀) (hl' : 0 ≤ L₁)
    (hd : ∀ i j, 0 ≤ u i j ∧ 0 ≤ v i j)
    (hsymm : ∀ i j, u i j = u j i ∧ v i j = v j i)
    (hH : (Fintype.card I : ℝ) ≤ L₁ * H^2)
    (hc : ∀ i, ((univ.filter (fun j => max (u i j) (v i j) ≤ 3*s)).card : ℝ) ≤ L₀*s^2) :
    let n := (Fintype.card I : ℝ)
    let G := target u v H s
    let J : Matrix I I ℝ := Matrix.of fun i j => 1/n-G i j
    let M := 6*L₀+100*L₁
    Real.sqrt (∑ i, ∑ j, (G i j)^2) ≤ Real.sqrt (9*M) * s / Real.sqrt n ∧
    ‖(Matrix.toEuclideanLin G).toContinuousLinearMap‖ ≤ M*s^2/n ∧
    Real.sqrt (∑ i, ∑ j, (J i j)^2) ≤ 4 ∧
    ‖(Matrix.toEuclideanLin J).toContinuousLinearMap‖ ≤ 4 := by
  intro n G J M
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hm : 0 ≤ M := by unfold M; positivity
  have hj : ∀ i j, |J i j| ≤ 4/n := fun i j => (envelopes u v H s hs h hd i j).2.2.1
  have hjr : ∀ i, ∑ j, |J i j| ≤ 4 := by
    intro i
    refine le_trans (sum_le_sum (s := univ) (fun j _ => hj i j)) ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    change n * (4/n) ≤ 4
    rw [mul_div_cancel₀ _ hn.ne']
  have hgr : ∀ i, ∑ j, |G i j| ≤ M*s^2/n := targetRows u v H s L₀ L₁ hs h hd hH hc
  have hgs (i j : I) : G i j = G j i := by
    dsimp only [G, target, Matrix.of_apply]
    rw [(hsymm i j).1,(hsymm i j).2]
  refine ⟨?_,opBound G _ (by positivity) hgs hgr,?_,opBound J 4 (by norm_num) ?_ hjr⟩
  · have hb := frobBound G (M*s^2/n) (9/n) (by positivity)
      (fun i j => (envelopes u v H s hs h hd i j).1) hgr
    have he : n * (9/n * (M*s^2/n)) = 9*M*s^2/n := by field_simp; ring
    change _ ≤ n * _ at hb
    rw [he] at hb
    have ha := Real.sqrt_le_sqrt hb
    rwa [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le] at ha
  · have hb := frobBound J 4 (4/n) (by positivity) hj hjr
    have he : n * (4/n * 4) = (4:ℝ)^2 := by field_simp; ring
    change _ ≤ n * _ at hb
    rw [he] at hb
    exact (Real.sqrt_le_sqrt hb).trans (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)).le
  · intro i j
    change 1/n - G i j = 1/n - G j i
    rw [hgs i j]

/-- Matrix transfer follows without entrywise assumptions on the score
dimension. Take E to be a matrix space equipped with operator norm. -/
theorem matrixDrift {I E : Type} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : I → I → ℝ) (H s : ℝ)
    (Δ : I → I → E) (hs : 0 < s) (h : 3*s ≤ H/2)
    (hd : ∀ i j, 0 ≤ u i j ∧ 0 ≤ v i j) :
    let n := (Fintype.card I : ℝ)
    let J := fun i j => 1/n - target u v H s i j
    ‖∑ i, ∑ j, J i j • Δ i j‖ ≤
      ((∑ i, ∑ j ∈ univ.filter (fun j => s < max (u i j) (v i j)), ‖Δ i j‖)/n)/(1-25*s^2/H^2) := by
  intro n J
  rw [sum_div, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_filter, sum_div, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_right
    (envelopes u v H s hs h hd i j).2.2.2 (norm_nonneg _))
  unfold n
  split <;> apply le_of_eq <;> ring


private theorem cellRank {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (cell : I → J) :
    (Matrix.of (RateBridge.cellWeight cell)).rank ≤ Fintype.card J := by
  let B : Matrix I J ℝ := Matrix.of fun i t => if cell i = t then 1 else 0
  let C : Matrix J I ℝ := Matrix.of fun t j =>
    if cell j = t then ((univ.filter (fun k => cell k = t)).card : ℝ)⁻¹ else 0
  have he : Matrix.of (RateBridge.cellWeight cell) = B*C := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [B, Matrix.of_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    rfl
  rw [he]
  exact (Matrix.rank_mul_le_left B C).trans B.rank_le_card_width

private theorem closeBy {a b d : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ⌊a/d⌋₊ = ⌊b/d⌋₊) : |a-b| ≤ d := by
  have h₁ := Nat.floor_le (div_nonneg ha hd.le)
  have h₂ := Nat.floor_le (div_nonneg hb hd.le)
  have h₃ := Nat.lt_floor_add_one (a/d)
  have h₄ := Nat.lt_floor_add_one (b/d)
  rw [he] at h₁ h₃
  have h₅ := (div_lt_iff₀ hd).mp (h₃.trans_le (add_le_add_right h₂ 1))
  have h₆ := (div_lt_iff₀ hd).mp (h₄.trans_le (add_le_add_right h₁ 1))
  rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at h₅ h₆
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Equal side lengths H/⌈H/R⌉, with empty cells allowed. Cell widths
control plain coordinate distances and therefore the shorter torus distances. -/
theorem partition {I : Type} [Fintype I] (H R : ℝ) (x y : I → ℝ)
    (hr : 0 < R) (h : R ≤ H/6)
    (hx : ∀ i, 0 ≤ x i ∧ x i < H ∧ 0 ≤ y i ∧ y i < H) :
    ∃ cell : I → Fin ⌈H/R⌉₊ × Fin ⌈H/R⌉₊,
      let A : Matrix I I ℝ := Matrix.of (RateBridge.cellWeight cell)
      (A.rank : ℝ) ≤ 4*H^2/R^2 ∧
      (∀ i j, cell i = cell j → max |x i - x j| |y i - y j| ≤ R) ∧
      (∀ i, (∀ j, 0 ≤ A i j) ∧ ∑ j, A i j = 1) ∧
      A.transpose = A ∧ A*A = A := by
  let K := ⌈H/R⌉₊
  let d := H/K
  have hH : 0 < H := by linarith
  have hk : H/R ≤ (K:ℝ) := Nat.le_ceil _
  have hkp := (div_pos hH hr).trans_le hk
  have hd : 0 < d := div_pos hH hkp
  have hdr : d ≤ R := (div_le_iff₀ hkp).mpr (by rw [mul_comm];exact (div_le_iff₀ hr).mp hk)
  have ht (a : ℝ) (ha : 0 ≤ a) (hb : a < H) : ⌊a/d⌋₊ < K := by
    rw [Nat.floor_lt (div_nonneg ha hd.le), div_lt_iff₀ hd]
    unfold d
    rwa [mul_div_cancel₀ _ hkp.ne']
  let c : I → Fin K × Fin K := fun i =>
    (⟨⌊x i/d⌋₊, ht _ (hx i).1 (hx i).2.1⟩, ⟨⌊y i/d⌋₊, ht _ (hx i).2.2.1 (hx i).2.2.2⟩)
  refine ⟨c, ?_, ?_, RateBridge.cellRows c, ?_, ?_⟩
  · have hh := cellRank c
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hh
    exact (show ((Matrix.of (RateBridge.cellWeight c)).rank : ℝ) ≤ (K:ℝ)^2 by
      exact_mod_cast hh).trans (RateBridge.mesh H R hr h)
  · intro i j he
    have hu : ⌊x i/d⌋₊ = ⌊x j/d⌋₊ := congrArg (fun z : Fin K × Fin K => z.1.val) he
    have hv : ⌊y i/d⌋₊ = ⌊y j/d⌋₊ := congrArg (fun z : Fin K × Fin K => z.2.val) he
    exact max_le ((closeBy hd (hx i).1 (hx j).1 hu).trans hdr)
      ((closeBy hd (hx i).2.2.1 (hx j).2.2.1 hv).trans hdr)
  · ext i j
    exact (RateBridge.cellProjector c j i).1
  · ext i j
    exact (RateBridge.cellProjector c i j).2


/-- Circular distance is the smaller of the two modular differences. -/
noncomputable def axis {h : ℕ} [NeZero h] (i j : Fin h) : ℝ :=
  min ((i-j).val : ℝ) ((j-i).val : ℝ)

private theorem sideCount {h : ℕ} [NeZero h] (s : ℕ) (hs : 0 < s) (x : Fin h) :
    (univ.filter (fun y : Fin h => axis x y ≤ 3*(s:ℝ))).card ≤ 8*s := by
  let T (g : Fin h ≃ Fin h) := univ.filter (fun y => (g y).val ≤ 3*s)
  have ht (g : Fin h ≃ Fin h) : (T g).card ≤ 3*s+1 := by
    rw [← card_range (3*s+1)]
    apply card_le_card_of_injOn (fun y => (g y).val)
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ.mpr (mem_filter.mp ha).2)
    · exact (Fin.val_injective.comp g.injective).injOn
  have hh : univ.filter (fun y : Fin h => axis x y ≤ 3*(s:ℝ)) ⊆
      T (Equiv.subLeft x) ∪ T (Equiv.subRight x) := by
    intro y hy
    have hz : min ((x-y).val : ℝ) ((y-x).val : ℝ) ≤ 3*(s:ℝ) := (mem_filter.mp hy).2
    simp only [T, mem_union, mem_filter, mem_univ, true_and, Equiv.subLeft_apply,
      Equiv.subRight_apply]
    exact_mod_cast min_le_iff.mp hz
  have h₁ := ht (Equiv.subLeft x)
  have h₂ := ht (Equiv.subRight x)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (by omega))

theorem gridCount {h : ℕ} [NeZero h] (s : ℕ) (hs : 0 < s) (x : Fin h × Fin h) :
    ((univ.filter (fun y : Fin h × Fin h =>
      max (axis x.1 y.1) (axis x.2 y.2) ≤ 3*(s:ℝ))).card : ℝ) ≤ 64*(s:ℝ)^2 := by
  let S (i : Fin h) := univ.filter (fun y => axis i y ≤ 3*(s:ℝ))
  have he : univ.filter (fun y : Fin h × Fin h =>
      max (axis x.1 y.1) (axis x.2 y.2) ≤ 3*(s:ℝ)) = S x.1 ×ˢ S x.2 := by
    ext y
    simp [S, max_le_iff]
  rw [he, card_product]
  have hc : ((S x.1).card * (S x.2).card : ℕ) ≤ 64*s^2 := by
    apply (Nat.mul_le_mul (sideCount s hs x.1) (sideCount s hs x.2)).trans
    apply le_of_eq
    ring
  exact_mod_cast hc

private theorem halfSum (h b : ℕ) (hb : 0 < b) (hh : b ≤ h) :
    ∑ i : Fin h, max (1 - (i.val:ℝ)/b) 0 = ((b:ℝ)+1)/2 := by
  let f : ℕ → ℝ := fun t => max (1-(t:ℝ)/b) 0
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hr : ∑ i ∈ Ico b h, f i = 0 := by
    apply sum_eq_zero
    intro i hi
    have hp : (b:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    exact max_eq_right (sub_nonpos.mpr ((one_le_div hb').mpr hp))
  have hf : ∑ i ∈ range b, f i = ∑ i ∈ range b, (1-(i:ℝ)/b) := by
    apply sum_congr rfl
    intro i hi
    have hp : (i:ℝ) < b := by exact_mod_cast mem_range.mp hi
    exact max_eq_left (sub_nonneg.mpr ((div_lt_one hb').mpr hp).le)
  have hsum : (∑ i ∈ range b, (i:ℝ))*2 = (b:ℝ)*(b-1) := by
    have he := congrArg (fun z : ℕ => (z:ℝ)) (sum_range_id_mul_two b)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
      Nat.cast_sub hb, Nat.cast_one] using he
  change ∑ i : Fin h, f i.val = _
  rw [Fin.sum_univ_eq_sum_range, ← sum_range_add_sum_Ico f hh, hr, add_zero, hf,
    sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
  field_simp
  nlinarith


private theorem axisSum {h : ℕ} [NeZero h] (b : ℕ) (hb : 0 < b) (hh : 2*b ≤ h)
    (i : Fin h) : ∑ j : Fin h, max (1 - axis i j/b) 0 = (b:ℝ) := by
  let f : Fin h → ℝ := fun a => max (1-(a.val:ℝ)/b) 0
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hf (j : Fin h) : max (1-axis i j/b) 0 =
      f ((Equiv.subLeft i) j) + f ((Equiv.subRight i) j) - (if i = j then 1 else 0) := by
    by_cases he : i = j
    · simp [he, axis, f]
    have hn : (i-j).val ≠ 0 := by
      intro hx
      exact he (sub_eq_zero.mp (Fin.val_injective hx))
    have ht : (j-i).val = h - (i-j).val := by
      rw [← neg_sub i j, Fin.coe_neg, Nat.mod_eq_of_lt
        (Nat.sub_lt (NeZero.pos h) (Nat.pos_of_ne_zero hn))]
    have hs : (i-j).val + (j-i).val = h := by
      rw [ht, Nat.add_sub_of_le (i-j).isLt.le]
    have heq : 2*(b:ℝ) ≤ ((i-j).val:ℝ) + (j-i).val := by exact_mod_cast hh.trans hs.ge
    dsimp only [axis, f, Equiv.subLeft_apply, Equiv.subRight_apply]
    rw [if_neg he, sub_zero]
    rcases le_total ((i-j).val:ℝ) ((j-i).val:ℝ) with hl|hl
    · have ha : 1 - ((j-i).val:ℝ)/b ≤ 0 := sub_nonpos.mpr ((one_le_div hb').mpr (by linarith))
      rw [min_eq_left hl, max_eq_right ha, add_zero]
    · have ha : 1 - ((i-j).val:ℝ)/b ≤ 0 := sub_nonpos.mpr ((one_le_div hb').mpr (by linarith))
      rw [min_eq_right hl, max_eq_right ha, zero_add]
  have hw : ∑ j, f j = ((b:ℝ)+1)/2 := halfSum h b hb (by omega)
  simp_rw [hf]
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp, Equiv.sum_comp,
    Fintype.sum_ite_eq, hw]
  ring

/-- Each row of the complete-grid centered square-window matrix sums
to zero, including the boundary b = h/2. -/
theorem gridCenter {h : ℕ} [NeZero h] (b : ℕ) (hb : 0 < b) (hh : 2*b ≤ h)
    (x : Fin h × Fin h) :
    ∑ y : Fin h × Fin h,
      (FlatTop.tent (axis x.1 y.1) (axis x.2 y.2) b - (b:ℝ)^2/(h:ℝ)^2)/(h:ℝ)^2 = 0 := by
  have hh' : (0:ℝ) < h := by exact_mod_cast NeZero.pos h
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← sq, mul_div_cancel₀ _ (sq_pos_of_pos hh').ne',
    Fintype.sum_prod_type]
  simp only [FlatTop.tent, ← mul_sum, axisSum b hb hh, ← sum_mul]
  ring


private theorem projPositive {I : Type} [Fintype I] (A : Matrix I I ℝ)
    (hs : A.transpose = A) (ha : A*A = A) (z : I → ℝ) :
    0 ≤ ∑ i, ∑ j, z i * A i j * z j := by
  have he (i j : I) : ∑ k, A i k * A j k = A i j := by
    change (A * A.transpose) i j = _
    rw [hs, ha]
  have hz : (∑ i, ∑ j, z i * A i j * z j) = ∑ k, (∑ i, z i * A i k)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, (z i * A i k) * (z j * A j k) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [← he i j, mul_sum, sum_mul]
        apply sum_congr rfl
        intro k _
        ring
      _ = ∑ i, ∑ k, ∑ j, (z i * A i k) * (z j * A j k) :=
        sum_congr rfl fun i _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        simp only [sq, sum_mul_sum]
  rw [hz]
  exact sum_nonneg fun k _ => sq_nonneg _

private theorem torusNonneg {H a b : ℝ} (ha : 0 ≤ a) (ha' : a < H)
    (hb : 0 ≤ b) (hb' : b < H) : 0 ≤ min |a-b| (H-|a-b|) := by
  exact le_min (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))

/-- Realise both geometric restrictions simultaneously. For rank-one
displacements B = vvᵀ, this specialization uses only ‖B‖ ≤ 1. -/
theorem localPerturbation {I E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (H R : ℝ) (x y : I → ℝ)
    (Δ : ℝ) (B : E) (hr : 0 < R) (h : R ≤ H/6)
    (hx : ∀ i, 0 ≤ x i ∧ x i < H ∧ 0 ≤ y i ∧ y i < H)
    (hΔ : 0 ≤ Δ) (hB : ‖B‖ ≤ 1) :
    ∃ A : Matrix I I ℝ,
      A.transpose = A ∧ A*A = A ∧ (A.rank : ℝ) ≤ 4*H^2/R^2 ∧
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ 1 ∧
      (∀ z : I → ℝ, 0 ≤ ∑ i, ∑ j, z i * A i j * z j) ∧
      let n := (Fintype.card I : ℝ)
      let Z := fun i j => (Δ*A i j) • B
      let dist := fun a b : ℝ => min |a-b| (H-|a-b|)
      let u := fun i j => dist (x i) (x j)
      let v := fun i j => dist (y i) (y j)
      (1/n) • (∑ i, ∑ j, Z i j) = Δ • B ∧
      ∀ s b : ℝ, 0 < s → 3*s ≤ H/2 → 0 ≤ b → (s < R → 36/11*Δ ≤ b) →
        let J := fun i j => 1/n - target u v H s i j
        (∑ i, ∑ j ∈ univ.filter (fun j => s < max (u i j) (v i j)), ‖Z i j‖)/n ≤ b ∧
        ‖∑ i, ∑ j, J i j • Z i j‖ ≤ b := by
  obtain ⟨cell,hk,hl,hw,hsy,ha⟩ := partition H R x y hr h hx
  let A : Matrix I I ℝ := Matrix.of (RateBridge.cellWeight cell)
  have he (i : I) : ∑ j, A i j = 1 := (hw i).2
  have hn0 (i j : I) : 0 ≤ A i j := (hw i).1 j
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨A,hsy,ha,hk,?_,projPositive A hsy ha,?_⟩
  · apply opBound A 1 zero_le_one
    · intro i j
      exact (RateBridge.cellProjector cell i j).1
    · intro i
      simpa only [abs_of_nonneg (hn0 i _)] using (he i).le
  intro n Z dist u v
  have hd (i j : I) : 0 ≤ u i j ∧ 0 ≤ v i j :=
    ⟨torusNonneg (hx i).1 (hx i).2.1 (hx j).1 (hx j).2.1,
     torusNonneg (hx i).2.2.1 (hx i).2.2.2 (hx j).2.2.1 (hx j).2.2.2⟩
  have hsum : ∑ i, ∑ j, Δ*A i j = n*Δ := by
    simp only [← mul_sum, he, mul_one, sum_const, card_univ, nsmul_eq_mul, n]
  constructor
  · unfold Z
    simp only [← sum_smul, hsum, ← mul_smul]
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hn.ne', one_mul]
  intro s b hs h₁ hb hsmall J
  let τ := (∑ i, ∑ j ∈ univ.filter (fun j => s < max (u i j) (v i j)), ‖Z i j‖)/n
  have hτ : 0 ≤ τ := div_nonneg
    (sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _) hn.le
  have ht : τ ≤ Δ := by
    apply (div_le_iff₀ hn).mpr
    rw [mul_comm Δ n, ← hsum]
    refine sum_le_sum fun i _ => ?_
    have hpos (j : I) := mul_nonneg hΔ (hn0 i j)
    refine le_trans (sum_le_sum (g := fun j => Δ*A i j) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hpos j)
    intro j _
    unfold Z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos j)]
    exact mul_le_of_le_one_right (hpos j) hB
  have htb : 36/11 * τ ≤ b := by
    rcases lt_or_ge s R with hss|hss
    · exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 36/11)).trans (hsmall hss)
    have hz : τ = 0 := by
      unfold τ
      rw [div_eq_mul_inv]
      apply mul_eq_zero_of_left
      refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
      have hn' : cell j ≠ cell i := by
        intro hc
        have hclose := (hl i j hc.symm).trans hss
        exact (not_le_of_gt (mem_filter.mp hj).2)
          ((max_le_max (min_le_left _ _) (min_le_left _ _)).trans hclose)
      simp [Z,A,RateBridge.cellWeight,hn']
    rw [hz, mul_zero]
    exact hb
  refine ⟨by linarith, (matrixDrift u v H s Z hs h₁ hd).trans ?_⟩
  have hD : 11/36 ≤ 1-25*s^2/H^2 := by linarith [(scales H s hs h₁).2.2]
  exact (div_le_div_of_nonneg_left hτ (by norm_num : (0:ℝ) < 11/36) hD).trans
    (by linarith)

end Geometry14
