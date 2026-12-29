import FullRate

open MeasureTheory Set LowerBridge
namespace FullRate

theorem expect_identifying {E I Z : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (h : ℕ)
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) (b : E)
    (s : Finset (Fin h)) (rule : Z → ((Fin h → I → ℝ) × ℝ) → ℝ × ℝ)
    (p B α : ℝ) :
    g b = 1 → 0 < h → 1 < p → 1 < B → 0 < α → α < 1 →
    B^(p-1)*p*freq h α ≤ gap p B →
    let P := FieldBridge.U.prod FieldBridge.U
    let μ := (Measure.pi (fun _ : Fin h => P)).prod ρ
    let D := fun (A : ℝ × ℝ → ℝ) (ω : (Fin h → ℝ × ℝ) × Z) =>
      rule ω.2 (Joint17.observe K g s (fun j => A (ω.1 j) • b))
    let good := fun (A : ℝ × ℝ → ℝ) (θ : ℝ) =>
      Measurable A ∧ Integrable A P ∧ (∫ x, A x ∂P) = 0 ∧
      Integrable (fun x => A x ^ 2) P ∧ (∫ x, A x ^ 2 ∂P) = θ ∧ 0 < θ ∧
      Integrable (fun x => (A x ^ 2)^p) P ∧ (∫ x, (A x ^ 2)^p ∂P) ≤ B^(p-1)*θ^p
    (∀ A θ, good A θ →
      Measurable (fun ω => (D A ω).1) ∧ Measurable (fun ω => (D A ω).2) ∧
      Integrable (fun ω => max ((D A ω).2 - (D A ω).1) 0) μ ∧
      1-α ≤ μ.real {ω | (D A ω).1 ≤ θ ∧ θ ≤ (D A ω).2}) →
    ∃ A, good A (1-freq h α) ∧ (∀ x, (g (A x • b))^2 = (A x)^2) ∧
      ((1-α)/2 * (gap p B)^(1/p)*((1-α)/2)^(1-1/p))/(h:ℝ)^(1-1/p) ≤
        (∫ ω, max ((D A ω).2 - (D A ω).1) 0 ∂μ)/(1-freq h α) :=
  identifying ρ h K g b s rule p B α
#print axioms identifying
end FullRate
