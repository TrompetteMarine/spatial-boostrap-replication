import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian
open MeasureTheory ProbabilityTheory
namespace SensorLift

theorem lift {I : Type} (s : Finset I) (w u : I → ℝ) (d p : ℝ)
    (hd : 0 ≤ d)
    (hm : ∀ t : ℝ, (∑ i ∈ s, w i * Real.exp (t * u i)) ≤ Real.exp (t^2 / (2*p)))
    (hi : Integrable (fun z => Real.exp (d*z^2/p)) (gaussianReal 0 1)) :
    (∑ i ∈ s, w i * Real.exp (d * (u i)^2)) ≤
      ∫ z, Real.exp (d*z^2/p) ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  let a := Real.sqrt (2*d)
  have ha : a^2 = 2*d := Real.sq_sqrt (by linarith)
  have hg (i : I) : (∫ z, Real.exp (a*u i*z) ∂μ) = Real.exp (d * (u i)^2) := by
    have h := mgf_gaussianReal (μ:=0) (v:=1) (X:=id) Measure.map_id (a*u i)
    unfold mgf at h
    simp only [id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, ha] at h
    exact h.trans (congrArg Real.exp (by ring))
  have hj (i : I) (_ : i ∈ s) : Integrable (fun z => w i * Real.exp (a*u i*z)) μ := by
    apply Integrable.const_mul
    by_contra hn
    have h := hg i
    rw [integral_undef hn] at h
    exact (Real.exp_pos _).ne' h.symm
  have H := integral_mono (integrable_finset_sum s hj) hi (by
    intro z
    have b := hm (a*z)
    rw [mul_pow, ha, show 2*d*z^2 / (2*p) = d*z^2 / p by ring] at b
    simpa only [mul_right_comm a z] using b)
  rw [integral_finset_sum s hj] at H
  simp only [integral_const_mul, hg] at H
  exact H
end SensorLift
