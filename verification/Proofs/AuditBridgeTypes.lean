import AuditBridge
open Finset MeasureTheory ProbabilityTheory
namespace AuditBridge

theorem expect_one : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p α : ℝ) (S : Sample μ p) (_hp : 1 < p) (_h2 : p ≤ 2) (_ha : 0 < α) (_h1 : α ≤ 1),
    0 < rad S α ∧ Integrable (avg S) μ ∧
    μ.real {ω | rad S α < |avg S ω-S.a|} ≤ α/3 ∧
    (∫ ω, |avg S ω-S.a| ∂μ) ≤ rad S α := @one

theorem expect_audit : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p α : ℝ) (X Y Z : Sample μ p) (_hp : 1 < p) (_h2 : p ≤ 2) (_ha : 0 < α) (_h1 : α ≤ 1),
    μ.real {ω | upper X Y Z α ω < |X.a + Y.a - Z.a|} ≤ α ∧
    Integrable (fun ω => max (upper X Y Z α ω - |X.a + Y.a - Z.a|) 0) μ ∧
    (∫ ω, max (upper X Y Z α ω - |X.a + Y.a - Z.a|) 0 ∂μ) ≤
      2 * (rad X α + rad Y α + rad Z α) := @audit

theorem expect_rareLower : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (p C γ α : ℝ) (j : ℕ) (D : Fin j → Set Ω)
    (_hj : 0 < j) (_ha : α < 1) (_hc : 0 ≤ C) (_hg : 0 ≤ γ)
    (_hu : Integrable (fun ω => max (U ω) 0) μ)
    (_hv : μ.real {ω | V ω < C * ((1-α)/(2*j))^(1-1/p) * γ} ≤ α)
    (_he : ∀ i, μ.real (D i) ≤ (1-α)/(2*j))
    (_hf : ∀ ω, (∀ i, ω ∉ D i) → U ω = V ω),
    C * ((1-α)/(2*j))^(1-1/p) * γ * ((1-α)/2) ≤ ∫ ω, max (U ω) 0 ∂μ := @rareLower

theorem expect_upperOrder : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (p α K : ℝ) (X Y Z : Sample μ p) (_hp : 1 < p) (_ha : 0 < α)
    (_hx : X.K ≤ K) (_hy : Y.K ≤ K) (_hz : Z.K ≤ K) (_hn : Z.n ≤ X.n),
    2 * (rad X α + rad Y α + rad Z α) ≤
      4 * (6/α)^(1/p) * K * ((Z.n:ℝ)^(-(1-1/p)) + (Y.n:ℝ)^(-(1-1/p))) := @upperOrder

theorem expect_lowerOrder : ∀ (C γ α p W : ℝ) (k m : ℕ) (_hk : 0 < k) (_hm : 0 < m)
    (_ha : α < 1)
    (_hu : C * ((1-α)/(2*k))^(1-1/p) * γ * ((1-α)/2) ≤ W)
    (_hv : C * ((1-α)/(2*m))^(1-1/p) * γ * ((1-α)/2) ≤ W),
    C * γ * ((1-α)/2)^(1-1/p) * ((1-α)/4) *
      ((k:ℝ)^(-(1-1/p)) + (m:ℝ)^(-(1-1/p))) ≤ W := @lowerOrder

#print axioms one
#print axioms audit
#print axioms rareLower
#print axioms upperOrder
#print axioms lowerOrder
end AuditBridge
