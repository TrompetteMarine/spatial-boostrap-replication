import Tilt
open MeasureTheory ProbabilityTheory
namespace SensorTilt
theorem expect_readings : ∀ {V J I : Type} [AddCommGroup V] [Module ℝ V]
    (A : J → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x h : V) (U V' : I → ℝ) (c : ℝ),
    (∀ j, A j x h = 0) → (∀ j, A j h x = 0) →
    (fun j i k => A j (c • (U i • x + V' i • h)) (c • (U k • x + V' k • h))) =
    (fun j i k => A j (c • (U i • x - V' i • h)) (c • (U k • x - V' k • h))) := @readings

theorem expect_invisible : ∀ {Ω E : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω ≃ᵐ Ω) (T : Ω → E) (w : Ω → ℝ) (f : E → ℝ) (τ : ℝ),
    MeasurePreserving R μ μ → (∀ ω, T (R ω) = T ω) → (∀ ω, w (R ω) = -w ω) →
    Integrable (fun ω => f (T ω)) μ → Integrable (fun ω => w ω * f (T ω)) μ →
    (∫ ω, (1+τ*w ω) * f (T ω) ∂μ) = ∫ ω, f (T ω) ∂μ := @invisible

theorem expect_cross : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V S T : Ω → ℝ) (v b τ : ℝ),
    IndepFun U V μ → IndepFun (fun ω => S ω * U ω) (fun ω => T ω * V ω) μ →
    Integrable U μ → Integrable V μ → Integrable (fun ω => S ω * U ω) μ →
    Integrable (fun ω => T ω * V ω) μ →
    (∫ ω, U ω ∂μ) = 0 → (∫ ω, S ω * U ω ∂μ) = v → (∫ ω, T ω * V ω ∂μ) = b →
    (∫ ω, (1 + τ * S ω * T ω) * U ω * V ω ∂μ) = τ * v * b := @cross

theorem expect_project : ∀ {ι : Type} (s : Finset ι) (g x h : ι → ℝ) (c : ℝ),
    (∑ i ∈ s, ∑ j ∈ s, g i * (c*(x i*h j+h i*x j)) * g j) =
    2*c*(∑ i ∈ s, g i*x i)*(∑ j ∈ s, g j*h j) := @project

theorem expect_spike : ∀ (u e : ℝ) (m : ℕ), |u| ≤ 1 → 0 ≤ e → e ≤ 1 →
    (1+e*(1/Real.sqrt (1-u^2/4)-1))^m ≤ Real.exp (m*e*u^2) := @spike

theorem expect_tilt : ∀ (u b e τ : ℝ) (m : ℕ), |b| ≤ |u| → 0 ≤ e → |τ| ≤ 1 →
    (1+e*τ^2*b^2)^m ≤ Real.exp (m*e*u^2) := @tilt

theorem expect_fourth : ∀ (M : ℝ), 1 ≤ M → 1+4*(M-1) ≤ M^4 := @fourth
#print axioms readings
#print axioms invisible
#print axioms cross
#print axioms project
#print axioms spike
#print axioms tilt
#print axioms fourth
end SensorTilt
