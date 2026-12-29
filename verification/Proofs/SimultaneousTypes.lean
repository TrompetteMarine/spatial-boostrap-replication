import Simultaneous
open Finset MeasureTheory ProbabilityTheory

namespace Simultaneous
variable {Ω : Type} [MeasurableSpace Ω]

theorem expect_transform : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (F u : ℝ), 0 < F → 0 < u → Measurable D → Mixture μ D F →
    (∫ x, Real.exp (-u * D x) ∂μ) ≤
    ∫ t : ℝ, (Real.sqrt (1 + 2*u*t^2))⁻¹ ∂gaussianReal 0 1 := @transform Ω _
#print axioms transform

theorem expect_budget : ∀ (j : ℕ) (u β : ℝ), 0 < j → 0 < u → 0 < β →
    lap u ^ j ≤ Real.exp (-u * ((j:ℝ) * ((Real.log β / (j:ℝ) - Real.log (lap u)) / u))) * β :=
  @budget
#print axioms budget

theorem expect_coverage {S : Type} [Fintype S] [Nonempty S] :
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (m n : ℕ)
      (T A : S → Ω → ℝ) (HT : S → Fin (m/2) → Ω → ℝ) (HA : S → Fin (n/2) → Ω → ℝ)
      (t a b u v : S → ℝ) (θ α : ℝ),
      0 ≤ θ → 0 < α → α ≤ 1 → (∀ s, |θ - t s - a s| ≤ b s) →
      let β := α / (4 * Fintype.card S)
      let r := fun s x => radius (m := m) (HT s) (u s) β x + radius (m := n) (HA s) (v s) β x + b s
      (∀ s, Inputs μ (m := m) (T s) (HT s) (t s) (u s) β) →
      (∀ s, Inputs μ (m := n) (A s) (HA s) (a s) (v s) β) →
      1-α ≤ μ.real {x | θ ∈ Set.Ici 0 ∩ (⋂ s, Set.Icc (T s x + A s x - r s x)
        (T s x + A s x + r s x))} := @coverage Ω _ S _ _
#print axioms coverage
end Simultaneous
