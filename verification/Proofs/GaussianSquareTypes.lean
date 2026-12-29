import GaussianSquare
open MeasureTheory ProbabilityTheory
namespace SensorSquare
theorem expect_square : ∀ d p : ℝ, 2 * (d / p) < 1 →
    Integrable (fun z => Real.exp (d*z^2/p)) (gaussianReal 0 1) ∧
    (∫ z, Real.exp (d*z^2/p) ∂gaussianReal 0 1) = (Real.sqrt (1 - 2 * (d / p)))⁻¹ :=
  @square
#print axioms square
end SensorSquare
