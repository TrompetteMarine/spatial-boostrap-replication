import Geometry14
open Finset
namespace Geometry14

theorem expect_windowNorms : ∀ {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (u v : I → I → ℝ) (H s L₀ L₁ : ℝ),
    0 < s → 3 * s ≤ H/2 → 0 ≤ L₀ → 0 ≤ L₁ →
    (∀ i j, 0 ≤ u i j ∧ 0 ≤ v i j) →
    (∀ i j, u i j = u j i ∧ v i j = v j i) →
    (Fintype.card I : ℝ) ≤ L₁ * H^2 →
    (∀ i, ((univ.filter (fun j => max (u i j) (v i j) ≤ 3*s)).card : ℝ) ≤ L₀*s^2) →
    let n := (Fintype.card I : ℝ)
    let K := fun (b : ℝ) i j => (FlatTop.tent (u i j) (v i j) b - b^2/H^2)/n
    let G : Matrix I I ℝ := Matrix.of fun i j =>
      (K s i j/2 - 4*K (2*s) i j + 9*K (3*s) i j/2)/(1-25*s^2/H^2)
    let J : Matrix I I ℝ := Matrix.of fun i j => 1/n - G i j
    let M := 6*L₀+100*L₁
    Real.sqrt (∑ i, ∑ j, (G i j)^2) ≤ Real.sqrt (9*M) * s / Real.sqrt n ∧
    ‖(Matrix.toEuclideanLin G).toContinuousLinearMap‖ ≤ M*s^2/n ∧
    Real.sqrt (∑ i, ∑ j, (J i j)^2) ≤ 4 ∧
    ‖(Matrix.toEuclideanLin J).toContinuousLinearMap‖ ≤ 4 := @windowNorms

theorem expect_matrixDrift : ∀ {I E : Type} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : I → I → ℝ) (H s : ℝ)
    (Δ : I → I → E),
    0 < s → 3*s ≤ H/2 → (∀ i j, 0 ≤ u i j ∧ 0 ≤ v i j) →
    let n := (Fintype.card I : ℝ)
    let K := fun (b : ℝ) i j => (FlatTop.tent (u i j) (v i j) b - b^2/H^2)/n
    let D := 1-25*s^2/H^2
    let J := fun i j => 1/n - (K s i j/2 - 4*K (2*s) i j + 9*K (3*s) i j/2)/D
    ‖∑ i, ∑ j, J i j • Δ i j‖ ≤
      ((∑ i, ∑ j ∈ univ.filter (fun j => s < max (u i j) (v i j)), ‖Δ i j‖)/n)/D :=
  @matrixDrift

#print axioms windowNorms
#print axioms matrixDrift

theorem expect_partition : ∀ {I : Type} [Fintype I] (H R : ℝ) (x y : I → ℝ),
    0 < R → R ≤ H/6 →
    (∀ i, 0 ≤ x i ∧ x i < H ∧ 0 ≤ y i ∧ y i < H) →
    ∃ cell : I → Fin ⌈H/R⌉₊ × Fin ⌈H/R⌉₊,
      let A : Matrix I I ℝ := Matrix.of (RateBridge.cellWeight cell)
      (A.rank : ℝ) ≤ 4*H^2/R^2 ∧
      (∀ i j, cell i = cell j → max |x i - x j| |y i - y j| ≤ R) ∧
      (∀ i, (∀ j, 0 ≤ A i j) ∧ ∑ j, A i j = 1) ∧
      A.transpose = A ∧ A*A = A := @partition

theorem expect_gridCount : ∀ {h : ℕ} [NeZero h] (s : ℕ), 0 < s →
    ∀ x : Fin h × Fin h,
    let d := fun i j : Fin h => (min (i-j).val (j-i).val : ℝ)
    ((univ.filter (fun y : Fin h × Fin h =>
      max (d x.1 y.1) (d x.2 y.2) ≤ 3*(s:ℝ))).card : ℝ) ≤ 64*(s:ℝ)^2 :=
  @gridCount

theorem expect_gridCenter : ∀ {h : ℕ} [NeZero h] (b : ℕ), 0 < b → 2*b ≤ h →
    ∀ x : Fin h × Fin h,
    let d := fun i j : Fin h => (min (i-j).val (j-i).val : ℝ)
    ∑ y : Fin h × Fin h,
      (FlatTop.tent (d x.1 y.1) (d x.2 y.2) b - (b:ℝ)^2/(h:ℝ)^2)/(h:ℝ)^2 = 0 :=
  @gridCenter

#print axioms partition
#print axioms gridCount
#print axioms gridCenter

theorem expect_localPerturbation : ∀ {I E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (H R : ℝ) (x y : I → ℝ)
    (Δ : ℝ) (B : E), 0 < R → R ≤ H/6 →
    (∀ i, 0 ≤ x i ∧ x i < H ∧ 0 ≤ y i ∧ y i < H) →
    0 ≤ Δ → ‖B‖ ≤ 1 →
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
        let K := fun (t : ℝ) i j => (FlatTop.tent (u i j) (v i j) t - t^2/H^2)/n
        let J := fun i j => 1/n - (K s i j/2 - 4*K (2*s) i j + 9*K (3*s) i j/2)/(1-25*s^2/H^2)
        (∑ i, ∑ j ∈ univ.filter (fun j => s < max (u i j) (v i j)), ‖Z i j‖)/n ≤ b ∧
        ‖∑ i, ∑ j, J i j • Z i j‖ ≤ b :=
  @localPerturbation
#print axioms localPerturbation
end Geometry14
