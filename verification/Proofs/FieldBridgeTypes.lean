import FieldBridge
open MeasureTheory Set TailBridge
namespace FieldBridge

theorem expect_uniformProbability : IsProbabilityMeasure U := @uniformProbability

theorem expect_drawIntegral : ∀ (r a b : ℝ) (_hr : 0 < r) (_hr' : r < 1),
    Integrable (draw r a b) U ∧ (∫ x, draw r a b x ∂U) = r*a+(1-r)*b := @drawIntegral

theorem expect_drawMoments : ∀ (m t p : ℝ) (_hm : 0 < m) (_hm' : m < 1) (_ht : 1 < t) (_hp : 1 < p),
    Integrable (W m t) U ∧ (∫ x, W m t x ∂U) = t ∧
    Integrable (fun x => W m t x ^ p) U ∧
    (∫ x, W m t x ^ p ∂U) ≤ (1/m)^(p-1)*t^p := @drawMoments

theorem expect_squareAmp : ∀ (m t : ℝ) (_hm : 0 < m) (_ht : 0 < t) (x : ℝ × ℝ),
    amp m t x ^ 2 = W m t x.2 := @squareAmp

theorem expect_signedCentered : ∀ (m t : ℝ) (_hm : 0 < m) (_hm' : m < 1) (_ht : 1 < t),
    Integrable (amp m t) (U.prod U) ∧ (∫ x, amp m t x ∂(U.prod U)) = 0 := @signedCentered

theorem expect_admissible : ∀ (m t p : ℝ) (_hm : 0 < m) (_hm' : m < 1) (_ht : 1 < t) (_hp : 1 < p),
    Integrable (amp m t) (U.prod U) ∧ (∫ x, amp m t x ∂(U.prod U)) = 0 ∧
    Integrable (fun x => amp m t x ^ 2) (U.prod U) ∧
    (∫ x, amp m t x ^ 2 ∂(U.prod U)) = t ∧
    Integrable (fun x => (amp m t x ^ 2)^p) (U.prod U) ∧
    (∫ x, (amp m t x ^ 2)^p ∂(U.prod U)) ≤ (1/m)^(p-1)*t^p := @admissible

theorem expect_rayReadings : ∀ {E β : Type} [AddCommGroup E] [Module ℝ E]
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (_hg : g v = 1)
    (_hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (m t : ℝ) (_hm : 0 < m) (_ht : 0 < t) (x : ℝ × ℝ),
    g (amp m t x • v) = amp m t x ∧
    (g (amp m t x • v))^2 = W m t x.2 ∧
    ∀ b, Q b (amp m t x • v) = W m t x.2 * Q b v := @rayReadings

theorem expect_constantRelease : ∀ {E β : Type} [AddCommGroup E] [Module ℝ E] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (_hg : g v = 1) (_hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (s : Fin j → ℝ) (s' : Fin n → ℝ)
    (_hs : ∀ i, (s i)^2 = 1) (_hs' : ∀ i, (s' i)^2 = 1),
    release g Q A (fun i => s i • v) (fun i => s' i • v) = baseline Q v A := @constantRelease

theorem expect_sameRelease : ∀ {E β : Type} [AddCommGroup E] [Module ℝ E] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (_hg : g v = 1) (_hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (_hnull : n = 0 ∨ ∀ b, Q b v = 0)
    (m t : ℝ) (_hm : 0 < m) (_ht : 1 < t)
    (s x : Fin j → ℝ) (s' y : Fin n → ℝ)
    (_hL : x ∈ Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t)))),
    release g Q A (panel v m t s x) (panel v m t s' y) = baseline Q v A := @sameRelease

theorem expect_fieldNecessity : ∀ {E β Ω : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (_hg : g v = 1) (_hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (_hnull : n = 0 ∨ ∀ b, Q b v = 0)
    (m p α : ℝ) (_hm : 0 < m) (_hm' : m < 1) (_hp : 1 < p)
    (_hj : 0 < j) (_ha : α ≤ (1-m)^j)
    (L R : Release β j n → Ω → ℝ)
    (_hl : Measurable (L (baseline Q v A))) (_hu : Measurable (R (baseline Q v A)))
    (_honest : ∀ t : ℝ, 1 < t →
      Integrable (amp m t) (U.prod U) → (∫ x, amp m t x ∂(U.prod U)) = 0 →
      Integrable (fun x => amp m t x ^ 2) (U.prod U) →
      (∫ x, amp m t x ^ 2 ∂(U.prod U)) = t →
      Integrable (fun x => (amp m t x ^ 2)^p) (U.prod U) →
      (∫ x, (amp m t x ^ 2)^p ∂(U.prod U)) ≤ (1/m)^(p-1)*t^p →
      ((trials j).prod (auxiliary j n ρ)).real
        {z | ¬ (L (data g Q v A m t z) z.2.2.2.2 ≤ t ∧
                    t ≤ R (data g Q v A m t z) z.2.2.2.2)} ≤ α),
    ¬ Integrable (fun ω => max (R (baseline Q v A) ω - L (baseline Q v A) ω) 0) ρ := @fieldNecessity

#print axioms uniformProbability
#print axioms drawIntegral
#print axioms drawMoments
#print axioms squareAmp
#print axioms signedCentered
#print axioms admissible
#print axioms rayReadings
#print axioms constantRelease
#print axioms sameRelease
#print axioms fieldNecessity
end FieldBridge
