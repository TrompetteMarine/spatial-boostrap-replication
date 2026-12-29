import GaussianSquare
import Transform
open Finset MeasureTheory ProbabilityTheory

namespace Calibration17
/-- Jensen for the transform of a variance mixture. We integrate an
exponential in a single auxiliary standard normal variate. -/
theorem jensen {I : Type} [Fintype I] (w v : I → ℝ) (u : ℝ)
    (hu : 0 < u) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1) (hv : ∀ i, 0 ≤ v i) :
    (Real.sqrt (1 + 2*u*(∑ i, w i*v i)))⁻¹ ≤
      ∑ i, w i * (Real.sqrt (1+2*u*v i))⁻¹ := by
  let G := gaussianReal 0 1
  let f (a t : ℝ) := Real.exp (-u*a*t^2)
  have aux (a : ℝ) (ha : 0 ≤ a) : Integrable (f a) G ∧
      (∫ t, f a t ∂G) = (Real.sqrt (1+2*u*a))⁻¹ := by
    have h : 2 * (-u * a / 1) < 1 := by nlinarith
    have p := SensorSquare.square (-u*a) 1 h
    simpa only [div_one, show 1 - 2 * (-u*a) = 1+2*u*a by ring, f, G] using p
  let a := ∑ i, w i * v i
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg (hw i) (hv i)
  have hi : ∀ i ∈ (univ : Finset I), Integrable (fun t => w i * f (v i) t) G :=
    fun i _ => (aux _ (hv i)).1.const_mul _
  rw [← (aux _ ha).2]
  calc
    _ ≤ ∫ t, ∑ i, w i * f (v i) t ∂G := by
      apply integral_mono (aux _ ha).1 (integrable_finset_sum univ hi)
      intro t
      have j := convexOn_exp.map_sum_le (t := univ) (p := fun i => -u*v i*t^2)
        (fun i _ => hw i) hs (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at j
      have h : -u*a*t^2 = ∑ i, w i * (-u*v i*t^2) := by
        unfold a
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun i _ => by ring
      change Real.exp (-u*a*t^2) ≤ _
      rw [h]
      exact j
    _ = _ := by
      rw [integral_finset_sum univ hi]
      exact sum_congr rfl fun i _ => by rw [integral_const_mul, (aux _ (hv i)).2]

/-- The nontrivial inequality after conditioning on one normal vector.
Only its univariate marginal laws are needed in this step. -/
theorem gaussianMix {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : I → Ω → ℝ) (d : I → ℝ) (F u : ℝ)
    (hf : 0 < F) (hu : 0 < u) (hd : (∑ i, d i ^ 2) = F ^ 2)
    (hm : ∀ i, Measurable (z i)) (hl : ∀ i, μ.map (z i) = gaussianReal 0 1) :
    (∫ x, (Real.sqrt (1+2*u*(∑ i, (d i ^ 2/F ^ 2)*(z i x)^2)))⁻¹ ∂μ) ≤
    ∫ t : ℝ, (Real.sqrt (1+2*u*t^2))⁻¹ ∂gaussianReal 0 1 := by
  let w (i : I) := d i ^ 2 / F ^ 2
  obtain ⟨hw,hs⟩ := SensorTransform.weights d F hf hd
  let f (t : ℝ) := (Real.sqrt (1+2*u*t^2))⁻¹
  have mf : Measurable f := by unfold f; fun_prop
  let E := ∫ t, f t ∂gaussianReal 0 1
  have h1 (i) : Integrable (fun x => f (z i x)) μ := by
    apply (integrable_const (1:ℝ)).mono' (mf.comp (hm i)).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖f (z i x)‖ ≤ 1
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.mpr (by nlinarith [mul_nonneg hu.le (sq_nonneg (z i x))])
  have hi : ∀ i ∈ (univ : Finset I), Integrable (fun x => w i * f (z i x)) μ :=
    fun i _ => (h1 i).const_mul _
  have hev (i) : (∫ x, f (z i x) ∂μ) = E := by
    unfold E
    rw [← hl i, integral_map (hm i).aemeasurable mf.aestronglyMeasurable]
  calc
    _ ≤ ∫ x, ∑ i, w i * f (z i x) ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all μ fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
      · exact integrable_finset_sum univ hi
      · exact ae_of_all μ fun x => jensen w (fun i => (z i x)^2) u hu hw hs (fun i => sq_nonneg _)
    _ = ∑ i, w i * E := by
      rw [integral_finset_sum univ hi]
      exact sum_congr rfl fun i _ => by rw [integral_const_mul, hev]
    _ = E := by rw [← sum_mul, show ∑ i, w i = 1 from hs, one_mul]
end Calibration17
