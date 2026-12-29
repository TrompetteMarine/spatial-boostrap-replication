import Pair17
open MeasureTheory
namespace Pair17
variable {E I : Type} [AddCommGroup E] [Module ℝ E]

/-- Comparison targets for I016, Theorem 2. Formulae for the full release
and coupled samples are expanded in the comparisons below. -/
theorem expect_rescale : ∀ (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (x z : E), (∀ i v w, K i v w = K i w v) →
    (∀ i, K i x z = 0) → g x * g z ≠ 0 → ∀ a b : ℝ,
    let y := ((a+b)/(2*g x)) • x
    let w := ((b-a)/(2*g z)) • z
    g (y-w) = a ∧ g (y+w) = b ∧
    ∀ i, K i (y-w) (y-w) = K i (y+w) (y+w) := @rescale E I _ _

theorem expect_zeroOne : ∀ (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (x z : E), (∀ i v w, K i v w = K i w v) →
    (∀ i, K i x z = 0) → g x * g z ≠ 0 →
    let u₀ := (1/(2*g x)) • x - (1/(2*g z)) • z
    let u₁ := (1/(2*g x)) • x + (1/(2*g z)) • z
    g u₀ = 0 ∧ g u₁ = 1 ∧ ∀ i, K i u₀ u₀ = K i u₁ u₁ := @zeroOne E I _ _

theorem expect_fromFailure [Fintype I] : ∀ (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ), (∀ i v w, K i v w = K i w v) →
    (¬ ∀ x, (g x) • g ∈ Submodule.span ℝ (Set.range fun i => K i x)) →
    ∀ a b : ℝ, ∃ u v : E, g u = a ∧ g v = b ∧ ∀ i, K i u u = K i v v :=
  @fromFailure E I _ _ _

theorem expect_unchanged {J : Type} : ∀ (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (s : Finset J) (u v : E) (base : J → E)
    (scale : J → ℝ) (rare tag : J → Bool),
    (∀ i, K i u u = K i v v) → (∀ j ∈ s, rare j = false) →
    let X := fun j => if rare j then scale j • u else base j
    let Y := fun j => if rare j then scale j • (if tag j then v else u) else base j
    ((fun j i => K i (X j) (X j)), ∑ j ∈ s, (g (X j))^2) =
    ((fun j i => K i (Y j) (Y j)), ∑ j ∈ s, (g (Y j))^2) :=
  @unchanged E I _ _ J

theorem expect_rareBound {J Ω : Type} [MeasurableSpace Ω] : ∀ (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (s : Finset J) (u v : E) (base : Ω → J → E)
    (scale : Ω → J → ℝ) (rare tag : Ω → J → Bool) (e : ℝ),
    (∀ i, K i u u = K i v v) → (∀ j ∈ s, μ.real {ω | rare ω j = true} ≤ e) →
    let X := fun ω j => if rare ω j then scale ω j • u else base ω j
    let Y := fun ω j => if rare ω j then scale ω j • (if tag ω j then v else u) else base ω j
    μ.real {ω | ((fun j i => K i (X ω j) (X ω j)), ∑ j ∈ s, (g (X ω j))^2) ≠
      ((fun j i => K i (Y ω j) (Y ω j)), ∑ j ∈ s, (g (Y ω j))^2)} ≤ (s.card:ℝ)*e :=
  @rareBound E I _ _ J Ω _

theorem expect_transfer {T Ω : Type} [MeasurableSpace Ω] :
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → T)
      (covers : Ω → T → Prop) (α d : ℝ), μ.real {ω | X ω ≠ Y ω} ≤ d →
      μ.real {ω | ¬covers ω (Y ω)} ≤ α → 1 - α - d ≤ μ.real {ω | covers ω (X ω)} :=
  @transfer T Ω _

#print axioms rescale
#print axioms zeroOne
#print axioms fromFailure
#print axioms unchanged
#print axioms rareBound
#print axioms transfer
end Pair17
