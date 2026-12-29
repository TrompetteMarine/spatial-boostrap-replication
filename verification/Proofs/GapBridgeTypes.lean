import GapBridge
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace GapBridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type} [Fintype I]

theorem expect_attained [Nontrivial E] :
    ∀ (K : I → E →ₗ[ℝ] E) (g : E) (l : E →L[ℝ] ℝ),
    let V := fun x => Submodule.span ℝ (range fun i => K i x)
    let G := fun x => |l x| * infDist g (V x : Set E)
    ∃ x, ‖x‖ = 1 ∧ ∀ y, ‖y‖ = 1 → G y ≤ G x := @attained E _ _ _ I _ _

omit [Fintype I] in
theorem expect_zeroCriterion :
    ∀ (K : I → E →ₗ[ℝ] E) (g : E) (l : E →L[ℝ] ℝ) (x : E), ‖x‖ = 1 →
    let V := fun x => Submodule.span ℝ (range fun i => K i x)
    let G := fun x => |l x| * infDist g (V x : Set E)
    (∀ y, ‖y‖ = 1 → G y ≤ G x) → (G x = 0 ↔ ∀ y, l y • g ∈ V y) :=
  @zeroCriterion E _ _ _ I

theorem expect_identification [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    ∀ (R : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (_hr : Function.Injective R)
    (g : E) (l : E →L[ℝ] ℝ) (_hl : ∀ y, R g y = l y)
    (K : I → E →ₗ[ℝ] E), (∀ i x y, R (K i x) y = R (K i y) x) →
    let V := fun x => Submodule.span ℝ (range fun i => K i x)
    let G := fun x => |l x| * infDist g (V x : Set E)
    ∃ x, ‖x‖ = 1 ∧ (∀ y, ‖y‖ = 1 → G y ≤ G x) ∧
    ((∀ μ ν : Measure E, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable (fun y => ‖y‖^2) μ → Integrable (fun y => ‖y‖^2) ν →
      (∫ y, y ∂μ) = 0 → (∫ y, y ∂ν) = 0 →
      μ.map (fun y i => R (K i y) y) = ν.map (fun y i => R (K i y) y) →
      (∫ y, (l y)^2 ∂μ) = ∫ y, (l y)^2 ∂ν) ↔ G x = 0) :=
  @identification E _ _ _ I _ _ _ _

theorem expect_euclidean :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    (K : I → V →ₗ[ℝ] V) (g : V), (∀ i x y, ⟪K i x,y⟫_ℝ = ⟪K i y,x⟫_ℝ) →
    let G := fun x => |⟪g,x⟫_ℝ| * infDist g (Submodule.span ℝ (range fun i => K i x) : Set V)
    ∃ x, ‖x‖ = 1 ∧ (∀ y, ‖y‖ = 1 → G y ≤ G x) ∧
    ((∀ μ ν : Measure V, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
     Integrable (fun y => ‖y‖^2) μ → Integrable (fun y => ‖y‖^2) ν →
     (∫ y, y ∂μ) = 0 → (∫ y, y ∂ν) = 0 →
     μ.map (fun y i => ⟪K i y,y⟫_ℝ) = ν.map (fun y i => ⟪K i y,y⟫_ℝ) →
     (∫ y, ⟪g,y⟫_ℝ^2 ∂μ) = ∫ y, ⟪g,y⟫_ℝ^2 ∂ν) ↔ G x = 0) := @euclidean I _
end GapBridge
