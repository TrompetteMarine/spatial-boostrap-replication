import Calibration17
open Finset MeasureTheory ProbabilityTheory
namespace Calibration17

theorem expect_jensen : ∀ {I : Type} [Fintype I] (w v : I → ℝ) (u : ℝ),
    0 < u → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, 0 ≤ v i) →
    (Real.sqrt (1 + 2*u*(∑ i, w i*v i)))⁻¹ ≤
      ∑ i, w i * (Real.sqrt (1+2*u*v i))⁻¹ := @jensen
#print axioms jensen

theorem expect_gaussianMix : ∀ {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : I → Ω → ℝ) (d : I → ℝ) (F u : ℝ),
    0 < F → 0 < u → (∑ i, d i ^ 2) = F ^ 2 →
    (∀ i, Measurable (z i)) → (∀ i, μ.map (z i) = gaussianReal 0 1) →
    (∫ x, (Real.sqrt (1+2*u*(∑ i, (d i ^ 2/F ^ 2)*(z i x)^2)))⁻¹ ∂μ) ≤
    ∫ t : ℝ, (Real.sqrt (1+2*u*t^2))⁻¹ ∂gaussianReal 0 1 := @gaussianMix
#print axioms gaussianMix
end Calibration17
