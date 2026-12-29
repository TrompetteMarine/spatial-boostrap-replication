import Transform
open MeasureTheory
namespace SensorTransform

theorem expect_rotation : ∀ {I : Type} [Fintype I] (w x y : I → ℝ),
    ((∑ i, w i * x i ^ 2) - (∑ i, w i * y i ^ 2))/2 =
    ∑ i, w i * ((x i+y i)*(x i-y i)/2) := @rotation
theorem expect_weights : ∀ {I : Type} [Fintype I] (w : I → ℝ)
    (F : ℝ), 0 < F → (∑ i, (w i)^2) = F^2 →
    (∀ i, 0 ≤ (w i)^2/F^2) ∧ (∑ i, (w i)^2/F^2) = 1 := @weights
theorem expect_transform : ∀ {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : I → ℝ) (X : I → Ω → ℝ) (L t : ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ i, Integrable (fun ω => Real.exp (X i ω)) μ) →
    (∀ i, (∫ ω, Real.exp (X i ω) ∂μ) ≤ L) →
    μ.real {ω | t ≤ ∑ i, w i * X i ω} ≤ L / Real.exp t := @transform
theorem expect_lowerTail : ∀ {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : I → ℝ) (X : I → Ω → ℝ)
    (L u t α : ℝ), 0 < u → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ i, Integrable (fun ω => Real.exp (-u * X i ω)) μ) →
    (∀ i, (∫ ω, Real.exp (-u * X i ω) ∂μ) ≤ L) →
    L ≤ α * Real.exp (-u*t) →
    μ.real {ω | (∑ i, w i * X i ω) ≤ t} ≤ α := @lowerTail
theorem expect_twoPoint : ∀ {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A B E : Set Ω)
    (α d : ℝ), μ.real A ≤ α → ν.real B ≤ α → μ.real B ≤ ν.real B + d →
    E ⊆ A ∪ B → μ.real E ≤ 2*α+d := @twoPoint

#print axioms rotation
#print axioms weights
#print axioms transform
#print axioms lowerTail
#print axioms twoPoint
end SensorTransform
