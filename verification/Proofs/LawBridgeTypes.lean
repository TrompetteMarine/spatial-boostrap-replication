import LawBridge
open MeasureTheory Set Metric
open scoped ENNReal
namespace LawBridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {I : Type} [Fintype I]

omit [MeasurableSpace E] [BorelSpace E] in
theorem expect_sublevel :
  ∀ (Q : E → I → ℝ) (W : E → ℝ), Continuous Q → Continuous W →
    ∀ c : ℝ, MeasurableSet (Q '' {x | W x ≤ c}) := @sublevel E _ _ _ I _

theorem expect_law :
  ∀ (Q : E → I → ℝ) (W : E → ℝ), Continuous Q → Continuous W →
    (∀ y z, Q y = Q z → W y = W z) →
    ∀ μ ν : Measure E, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
     μ.map Q = ν.map Q → μ.map W = ν.map W := @law E _ _ _ _ _ I _

theorem expect_population :
  ∀ (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
    (∀ i x y, K i x y = K i y x) → (∀ x y, P x y = P y x) →
   ((∀ μ ν : Measure E, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable (fun x => ‖x‖^2) μ → Integrable (fun x => ‖x‖^2) ν →
    (∫ x, x ∂μ) = 0 → (∫ x, x ∂ν) = 0 →
    μ.map (fun x i => K i x x) = ν.map (fun x i => K i x x) →
    (∫ x, P x x ∂μ) = ∫ x, P x x ∂ν) ↔
    ∀ x, P x ∈ Submodule.span ℝ (range fun i => K i x)) := @population E _ _ _ _ _ I _

omit [MeasurableSpace E] [BorelSpace E] in
theorem expect_contQuad :
   ∀ P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, Continuous fun x => P x x := @contQuad E _ _ _
theorem expect_fair :
   ∀ x : E, IsProbabilityMeasure ((1/2:ℝ≥0∞) • (Measure.dirac x + Measure.dirac (-x))) ∧
   Integrable (fun y : E => ‖y‖^2) ((1/2:ℝ≥0∞) • (Measure.dirac x + Measure.dirac (-x))) ∧
   (∫ y, y ∂((1/2:ℝ≥0∞) • (Measure.dirac x + Measure.dirac (-x)))) = 0 :=
  @fair E _ _ _ _ _
end LawBridge
