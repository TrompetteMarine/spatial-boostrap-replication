import Endpoint17
open MeasureTheory Set TailBridge FieldBridge
namespace Endpoint17
theorem expect_mass {E β Ω : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (m p α : ℝ) (V : Release β j n → Ω → EReal) :
    g v = 1 → (∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v) →
    (n = 0 ∨ ∀ b, Q b v = 0) → 0 < m → m < 1 → 1 < p →
    MeasurableSet {ω | V (baseline Q v A) ω = ⊤} →
    (∀ t : ℝ, 1 < t →
      Integrable (amp m t) (U.prod U) → (∫ x, amp m t x ∂(U.prod U)) = 0 →
      Integrable (fun x => amp m t x ^ 2) (U.prod U) →
      (∫ x, amp m t x ^ 2 ∂(U.prod U)) = t →
      Integrable (fun x => (amp m t x ^ 2)^p) (U.prod U) →
      (∫ x, (amp m t x ^ 2)^p ∂(U.prod U)) ≤ (1/m)^(p-1)*t^p →
      ((trials j).prod (auxiliary j n ρ)).real
        {z | V (data g Q v A m t z) z.2.2.2.2 < (t:EReal)} ≤ α) →
    1-α/(1-m)^j ≤ ρ.real {ω | V (baseline Q v A) ω = ⊤} :=
  mass ρ g Q v A m p α V
#print axioms mass
end Endpoint17
