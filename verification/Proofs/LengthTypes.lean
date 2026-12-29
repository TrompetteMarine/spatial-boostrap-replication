import Length
open MeasureTheory
namespace HtLength
theorem expect_infinite : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (m : ℝ), 0 < m →
    Measurable l → Measurable u →
    (∀ t : ℝ, 1 < t → m/t ≤ μ.real {ω | l ω ≤ t ∧ t ≤ u ω}) →
    ¬ Integrable (fun ω => max (u ω - l ω) 0) μ := @infinite
#print axioms infinite
end HtLength
