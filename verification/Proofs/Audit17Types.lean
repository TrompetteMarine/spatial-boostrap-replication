import Audit17

/- I017. Contracts for the scalar audit results, including the empty audit.
   m = 1/B, p = ν. The field experiment includes the auxiliary random seed. -/
open MeasureTheory Set TailBridge FieldBridge
namespace Audit17

theorem expect_inclusion :
    ∀ (j : ℕ) (m t α δ : ℝ), 0 < m → m < 1 → 1 < t → 0 ≤ α → α < 1 →
      α ≤ (1-m)^j → ((1-m)/(1-m/t))^j * (1-δ) ≤ α →
      ((1-α)*m)/t ≤ δ := @inclusion

theorem expect_fieldNecessity :
    ∀ {E β Ω : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]
      (ρ : Measure Ω) [IsProbabilityMeasure ρ] {j n : ℕ}
      (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j)),
      g v = 1 → (∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v) →
      (n = 0 ∨ ∀ b, Q b v = 0) →
      ∀ (m p α : ℝ), 0 < m → m < 1 → 1 < p → 0 ≤ α → α < 1 → α ≤ (1-m)^j →
      ∀ (L R : Release β j n → Ω → ℝ),
      Measurable (L (baseline Q v A)) → Measurable (R (baseline Q v A)) →
      (∀ t : ℝ, 1 < t →
        Integrable (amp m t) (U.prod U) → (∫ x, amp m t x ∂(U.prod U)) = 0 →
        Integrable (fun x => amp m t x ^ 2) (U.prod U) →
        (∫ x, amp m t x ^ 2 ∂(U.prod U)) = t →
        Integrable (fun x => (amp m t x ^ 2)^p) (U.prod U) →
        (∫ x, (amp m t x ^ 2)^p ∂(U.prod U)) ≤ (1/m)^(p-1)*t^p →
        ((trials j).prod (auxiliary j n ρ)).real
          {z | ¬ (L (data g Q v A m t z) z.2.2.2.2 ≤ t ∧
                  t ≤ R (data g Q v A m t z) z.2.2.2.2)} ≤ α) →
      ¬ Integrable (fun ω => max (R (baseline Q v A) ω - L (baseline Q v A) ω) 0) ρ :=
  @Audit17.fieldNecessity

theorem expect_logarithmic :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (j : ℕ) (m α p T : ℝ), 1 < p → 1 ≤ T →
      ∀ (L R : ℝ → Ω → ℝ), 0 < m → m < 1 → 0 ≤ α → α < 1 → α ≤ (1-m)^j →
      Measurable (L j) → Measurable (R j) →
      (∀ t : ℝ, 1 < t → t ≤ T →
        (∫ x, W m t x ∂U) = t →
        (∫ x, W m t x ^ p ∂U) ≤ (1/m)^(p-1)*t^p →
        ((trials j).prod μ).real
          {z | ¬ (L (∑ i, W m t (z.1 i)) z.2 ≤ t ∧
                  t ≤ R (∑ i, W m t (z.1 i)) z.2)} ≤ α) →
      Integrable (fun ω => max (R j ω - L j ω) 0) μ →
      (1-α)*m*Real.log T ≤ ∫ ω, max (R j ω - L j ω) 0 ∂μ :=
  @logarithmic

theorem expect_infiniteMass :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (V : Ω → EReal) (θ α : ℝ) (k : ℕ),
      (∀ r : ℝ, 0 < r → r < 1 → ∀ t : ℝ, θ < t →
        r^k * μ.real {ω | V ω < (t : EReal)} ≤ α) →
      1-α ≤ μ.real {ω | V ω = ⊤} :=
  @infiniteMass

#print axioms Audit17.inclusion
#print axioms Audit17.fieldNecessity
#print axioms Audit17.logarithmic
#print axioms Audit17.infiniteMass
end Audit17
