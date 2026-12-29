import Drift
open MeasureTheory
namespace DriftAudit
theorem expect_threeMeans : ∀ a b t x y z r s h : ℝ, |x-a| ≤ r → |y-b| ≤ s → |z-t| ≤ h →
    |(a+b)-t| ≤ |x+y-z| + (r+s+h) := @threeMeans
theorem expect_calibrate : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ) (a b t r s h α : ℝ),
    μ.real {ω | r < |X ω-a|} ≤ α/3 →
    μ.real {ω | s < |Y ω-b|} ≤ α/3 →
    μ.real {ω | h < |Z ω-t|} ≤ α/3 →
    μ.real {ω | |X ω+Y ω-Z ω|+(r+s+h) < |a+b-t|} ≤ α := @calibrate
theorem expect_excess : ∀ a b t x y z r s h : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ h →
    max (|x+y-z| + (r+s+h) - |a+b-t|) 0 ≤
      |x-a| + |y-b| + |z-t| + (r+s+h) := @excess
theorem expect_coupled : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U V : Ω → ℝ) (α d e : ℝ), 0 ≤ d →
    Integrable (fun ω => max (U ω) 0) μ → μ.real {ω | V ω < d} ≤ α →
    μ.real {ω | U ω ≠ V ω} ≤ e →
    d * (1-α-e) ≤ ∫ ω, max (U ω) 0 ∂μ := @coupled
theorem expect_maskMoment : ∀ (e scale ν : ℝ), 0 < e → 1 < ν → 0 ≤ scale →
    e * (scale * e ^ (-(1:ℝ)/ν)) ^ ν = scale ^ ν := @maskMoment
theorem expect_gap : ∀ (e ν : ℝ), 0 < e →
    e * e ^ (-(1:ℝ)/ν) = e ^ (1-1/ν) := @gap
#print axioms threeMeans
#print axioms calibrate
#print axioms excess
#print axioms coupled
#print axioms maskMoment
#print axioms gap
end DriftAudit
