import Lift
open MeasureTheory ProbabilityTheory
namespace SensorLift

theorem expect_lift : ∀ {I : Type} (s : Finset I) (w u : I → ℝ) (d p : ℝ),
    0 ≤ d →
    (∀ t : ℝ, (∑ i ∈ s, w i * Real.exp (t * u i)) ≤ Real.exp (t^2 / (2*p))) →
    Integrable (fun z => Real.exp (d*z^2/p)) (gaussianReal 0 1) →
    (∑ i ∈ s, w i * Real.exp (d * (u i)^2)) ≤
      ∫ z, Real.exp (d*z^2/p) ∂gaussianReal 0 1 := @lift

#print axioms lift
end SensorLift
