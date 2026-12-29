import RateBridge
open Finset MeasureTheory
namespace RateBridge

theorem expect_finiteProfile : ∀ {I : Type} (S : Finset I) (hS : S.Nonempty)
    (b s : I → ℝ) (C A t : ℝ) (_hC : 0 ≤ C) (_hA : 0 ≤ A) (_ht : 0 ≤ t)
    (_hb : ∀ i ∈ S, 0 ≤ b i) (_hs : ∀ i ∈ S, 0 ≤ s i),
    let r := min C (A + S.inf' hS (fun i => b i + t * s i))
    let l := min C (S.inf' hS (fun i => max (b i) (t * s i)))
    max (min C A) l ≤ r ∧ r ≤ min C A + 2 * l := @finiteProfile

theorem expect_budget : ∀ {I : Type} (S : Finset I) (hS : S.Nonempty) (b s : I → ℝ)
    (C t : ℝ) (_ht : 0 < t) (i : I) (_hi : i ∈ S),
    let l := min C (S.inf' hS (fun j => max (b j) (t * s j)))
    s i < l / t → l ≤ b i := @budget

theorem expect_logKernel : ∀ (x : ℝ) (_hx : 0 ≤ x) (_h : x ≤ 1/4),
    -Real.log (1-x) ≤ (4/3)*x := @logKernel

theorem expect_gaussianOverlap : ∀ (u θ N : ℝ) (_hu : |u| ≤ 1) (_ht : |θ| ≤ 1/2) (_hN : 0 ≤ N),
    (1-θ^2*u^2) ^ (-N/2) ≤ Real.exp (N*θ^2*u^2) := @gaussianOverlap

theorem expect_logPair : ∀ (t μ : ℝ) (_h : |t * μ| ≤ 1/4),
    -(1/2) * Real.log (1-4*t^2*μ^2) ≤ (8/3)*t^2*μ^2 := @logPair

theorem expect_archiveExponent : ∀ (m p C c : ℝ) (_hm : 0 < m) (_hp : 0 < p) (_hC : 0 < C),
    let A := C * min 1 (Real.sqrt (p/m))
    m * (2*c*A/C)^2 / p ≤ 4*c^2 := @archiveExponent

theorem expect_cellExponent : ∀ (m p C c D H n l t : ℝ) (_hm : 0 < m) (_hp : 0 < p)
    (_hC : 0 < C) (_hn : 0 < n) (_hl : 0 < l)
    (_ht2 : t^2 = C^2 * (p/m) / n) (_hD : D ≤ 4*H^2 / (l/t)^2),
    m * D * (2*c*l/C)^2 / p ≤ 16*c^2*H^2/n := @cellExponent

theorem expect_cellRows : ∀ {I J : Type} [Fintype I] [DecidableEq J] (cell : I → J) (i : I),
    (∀ j, 0 ≤ cellWeight cell i j) ∧ ∑ j, cellWeight cell i j = 1 := @cellRows

theorem expect_cellProjector : ∀ {I J : Type} [Fintype I] [DecidableEq J] (cell : I → J) (i k : I),
    cellWeight cell i k = cellWeight cell k i ∧
    ∑ j, cellWeight cell i j * cellWeight cell j k = cellWeight cell i k := @cellProjector

theorem expect_cellDrift : ∀ {I J : Type} [Fintype I] [Nonempty I] [DecidableEq J] (cell : I → J)
    (w : I → I → ℝ) (Δ R s b : ℝ) (_hd : 0 ≤ Δ) (_hb : 0 ≤ b)
    (_hw : ∀ i j, |w i j| ≤ 36/11)
    (_hz : R ≤ s → ∀ i j, cell j = cell i → w i j = 0)
    (_hsmall : s < R → Δ * (36/11) ≤ b),
    |Δ * ((∑ i, ∑ j, cellWeight cell i j * w i j) / Fintype.card I)| ≤ b := @cellDrift

theorem expect_signMGF : ∀ {p : ℕ} (_hp : 0 < p) (v : Fin p → Bool) (t : ℝ),
    (∑ w : Fin p → Bool, ((2:ℝ)^p)⁻¹ * Real.exp (t * overlap v w)) ≤
      Real.exp (t^2 / (2*p)) := @signMGF

theorem expect_mass : ∀ (p : ℕ),
    (∑ _ : Fin p → Bool, ((2:ℝ)^p)⁻¹) = 1 := @mass

theorem expect_signSquare : ∀ {p : ℕ} (_hp : 0 < p) (d : ℝ) (_hd : 0 ≤ d)
    (_ht : 2 * (d / p) < 1),
    (∑ v : Fin p → Bool, ∑ w : Fin p → Bool,
      ((2:ℝ)^p)⁻¹ * ((2:ℝ)^p)⁻¹ * Real.exp (d * (overlap v w)^2)) ≤
      (Real.sqrt (1 - 2 * (d / p)))⁻¹ := @signSquare

theorem expect_signTransfer : ∀ {p : ℕ} (_hp : 0 < p) {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Measure H) (obs : H → Ω)
    (L : (Fin p → Bool) → Ω → ℝ) (d ρ : ℝ) (_hd : 0 ≤ d) (_ht : 2 * (d / p) < 1)
    (_hr : 0 ≤ ρ) (_hr' : (Real.sqrt (1 - 2 * (d / p)))⁻¹ ≤ 1 + ρ^2)
    (_hi : ∀ i, Integrable (L i) μ) (_h1 : ∀ i, (∫ ω, L i ω ∂μ) = 1)
    (_hj : ∀ i j, Integrable (fun ω => L i ω * L j ω) μ)
    (_hk : ∀ i j, (∫ ω, L i ω * L j ω ∂μ) ≤ Real.exp (d * (overlap i j)^2))
    (_he : ∀ A : Set Ω, MeasurableSet A → η.real (obs ⁻¹' A) =
      ∫ ω, A.indicator (fun a => ∑ i, ((2:ℝ)^p)⁻¹ * L i a) ω ∂μ),
    ∀ A : Set Ω, MeasurableSet A → μ.real A ≤ η.real (obs ⁻¹' A) + ρ := @signTransfer

theorem expect_mesh : ∀ (H R : ℝ) (_hr : 0 < R) (_h : R ≤ H/6),
    (⌈H/R⌉₊ : ℝ)^2 ≤ 4 * H^2 / R^2 := @mesh

theorem expect_rareCell : ∀ (p m c₀ C H n l D t a : ℝ) (_hp : 0 < p) (_hm : 0 < m)
    (_hc : 0 < c₀) (_hC : 0 < C) (_hH : 0 < H) (_hn : 0 < n) (_hl : 0 < l)
    (_ht : t = C * (p/m)^a / Real.sqrt n) (_hD : D ≤ 4*H^2/(l/t)^2),
    l * (c₀ * (p/m))^(-a) * Real.sqrt D ≤ 2*C*c₀^(-a)*H/Real.sqrt n := @rareCell

theorem expect_smallRadius : ∀ (x ρ : ℝ) (_hx : 0 ≤ x) (_hρ : 0 ≤ ρ) (_hr : ρ ≤ 1)
    (_hb : x ≤ ρ^2/4),
    2*x < 1 ∧ (Real.sqrt (1-2*x))⁻¹ ≤ 1 + ρ^2 := @smallRadius

theorem expect_pairedLower : ∀ {p : ℕ} (_hp : 0 < p) {Ω H T : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] [PseudoMetricSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Measure H) [IsProbabilityMeasure η]
    (obs : H → Ω) (L : (Fin p → Bool) → Ω → ℝ) (d ρ : ℝ)
    (_hd : 0 ≤ d) (_hr : 0 ≤ ρ) (_hr1 : ρ ≤ 1) (_hb : d/p ≤ ρ^2/4)
    (_hi : ∀ i, Integrable (L i) μ) (_h1 : ∀ i, (∫ ω, L i ω ∂μ) = 1)
    (_hj : ∀ i j, Integrable (fun ω => L i ω * L j ω) μ)
    (_hk : ∀ i j, (∫ ω, L i ω * L j ω ∂μ) ≤ Real.exp (d * (overlap i j)^2))
    (_he : ∀ A : Set Ω, MeasurableSet A → η.real (obs ⁻¹' A) =
      ∫ ω, A.indicator (fun a => ∑ i, ((2:ℝ)^p)⁻¹ * L i a) ω ∂μ)
    (alt : H → T) (x : T) (est : Ω → T) (I : Ω → Set T)
    (D : Ω → ℝ) (δ α : ℝ) (_hδ : 0 < δ) (_hg : ∀ z, δ ≤ dist x (alt z))
    (_hme : MeasurableSet {ω | dist (est ω) x < δ/2})
    (_h0e : Integrable (fun ω => dist (est ω) x) μ)
    (_h1e : Integrable (fun z => dist (est (obs z)) (alt z)) η)
    (_hm : MeasurableSet {ω | x ∈ I ω ∧ D ω < δ})
    (_h0d : μ.real {ω | x ∉ I ω} ≤ α) (_h1d : η.real {z | alt z ∉ I (obs z)} ≤ α)
    (_heb : ∀ ω a b, a ∈ I ω → b ∈ I ω → dist a b ≤ D ω)
    (_hn : ∀ ω, 0 ≤ D ω) (_hid : Integrable D μ),
    δ*(1-ρ)/4 ≤ max (∫ ω, dist (est ω) x ∂μ) (∫ z, dist (est (obs z)) (alt z) ∂η) ∧
    δ*(1-2*α-ρ) ≤ ∫ ω, D ω ∂μ := @pairedLower

#print axioms finiteProfile
#print axioms budget
#print axioms logKernel
#print axioms gaussianOverlap
#print axioms logPair
#print axioms archiveExponent
#print axioms cellExponent
#print axioms cellRows
#print axioms cellProjector
#print axioms cellDrift
#print axioms signMGF
#print axioms mass
#print axioms signSquare
#print axioms signTransfer
#print axioms mesh
#print axioms rareCell
#print axioms smallRadius
#print axioms pairedLower
end RateBridge
