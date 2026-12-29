import Joint17
open MeasureTheory Set LowerBridge
namespace Joint17
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Expected score and joint data formulae fixed before proof construction. -/
theorem expect_drawEq :
    ∀ (b u v : E) (M a : ℝ) (r t : Bool), draw b u v M a r t =
      if r then (a * Real.sqrt M) • (if t then v else u) else a • b :=
  @drawEq E _ _

theorem expect_observeEq {I J : Type} :
    ∀ (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) (s : Finset J) (X : J → E),
    observe K g s X = ((fun j i => K i (X j) (X j)), ∑ j ∈ s, (g (X j))^2) :=
  @observeEq E _ _ I J

theorem expect_scoreMoment {Ω : Type} [MeasurableSpace Ω] :
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (g : E →ₗ[ℝ] ℝ)
      (b u v : E) (M e t p : ℝ) (sgn : Ω → ℝ) (r z : Ω → Bool),
      g b = 1 → g u = 0 → g v = 1 → 0 ≤ M → 0 < p → (∀ ω, sgn ω ^ 2 = 1) →
      MeasurableSet {ω | r ω = true} → MeasurableSet {ω | r ω = true ∧ z ω = true} →
      μ.real {ω | r ω = true} = e → μ.real {ω | r ω = true ∧ z ω = true} = e*t →
      let W := fun ω => (g (draw b u v M (sgn ω) (r ω) (z ω)))^2
      Integrable (fun ω => W ω ^ p) μ ∧ (∫ ω, W ω ^ p ∂μ) = 1-e + e*t*M^p :=
  @scoreMoment E _ _ Ω _

theorem expect_jointRate {I J Ω Z : Type} [MeasurableSpace Ω] {h : ℕ} :
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
      (g : E →ₗ[ℝ] ℝ) (b x z : E) (A : Fin h ↪ J)
      (p B α : ℝ) (sgn : Ω → J → ℝ) (rare : Ω → J → Bool)
      (tag : ℝ → Ω → J → Bool) (seed : Ω → Z)
      (rule : Z → ((J → I → ℝ) × ℝ) → ℝ × ℝ),
      (∀ i v w, K i v w = K i w v) → (∀ i, K i x z = 0) → g x * g z ≠ 0 →
      g b = 1 → 0 < h → 1 < p → 1 < B → 0 < α → α < 1 →
      B^(p-1)*p*freq h α ≤ gap p B →
      (∀ ω j, sgn ω j ^ 2 = 1) → (∀ ω j, tag 0 ω j = false) →
      (∀ j, MeasurableSet {ω | rare ω j = true}) →
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ j, MeasurableSet {ω | rare ω j = true ∧ tag t ω j = true}) →
      (∀ j, μ.real {ω | rare ω j = true} = freq h α) →
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ j, μ.real {ω | rare ω j = true ∧ tag t ω j = true} = freq h α*t) →
      let u := (1/(2*g x)) • x - (1/(2*g z)) • z
      let v := (1/(2*g x)) • x + (1/(2*g z)) • z
      let X := fun t ω j => draw b u v (height p B (freq h α)) (sgn ω j) (rare ω j) (tag t ω j)
      let W := fun t j ω => (g (X t ω j))^2
      let D := fun t ω => rule (seed ω) (observe K g (Finset.univ.map A) (X t ω))
      Measurable (fun ω => (D 0 ω).1) → Measurable (fun ω => (D 0 ω).2) →
      Integrable (fun ω => max ((D 0 ω).2 - (D 0 ω).1) 0) μ →
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ θ : ℝ, 0 < θ →
        (∀ j, Integrable (W t j) μ ∧ (∫ ω, W t j ω ∂μ) = θ ∧
          Integrable (fun ω => (W t j ω)^p) μ ∧ (∫ ω, (W t j ω)^p ∂μ) ≤ B^(p-1)*θ^p) →
        1-α ≤ μ.real {ω | (D t ω).1 ≤ θ ∧ θ ≤ (D t ω).2}) →
      (∀ j, (∫ ω, W 0 j ω ∂μ) = 1-freq h α) ∧
      ((1-α)/2 * (gap p B)^(1/p)*((1-α)/2)^(1-1/p))/(h:ℝ)^(1-1/p) ≤
       (∫ ω, max ((D 0 ω).2 - (D 0 ω).1) 0 ∂μ)/(1-freq h α) :=
  @jointRate E _ _ I J Ω Z _ h

#print axioms drawEq
#print axioms observeEq
#print axioms scoreMoment
#print axioms jointRate
end Joint17
