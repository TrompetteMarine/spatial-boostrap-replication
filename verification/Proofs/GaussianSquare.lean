import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian
open MeasureTheory ProbabilityTheory
namespace SensorSquare
theorem square (d p : ℝ) (hd : 2 * (d / p) < 1) :
    Integrable (fun z => Real.exp (d*z^2/p)) (gaussianReal 0 1) ∧
    (∫ z, Real.exp (d*z^2/p) ∂gaussianReal 0 1) = (Real.sqrt (1 - 2 * (d / p)))⁻¹ := by
  classical
  have hd2 : 0 < 1 - 2 * (d / p) := sub_pos.mpr hd
  have hp := Real.pi_pos
  have h : (∫ z, Real.exp (d*z^2/p) ∂gaussianReal 0 1) =
      (Real.sqrt (1 - 2 * (d / p)))⁻¹ := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have he (z : ℝ) : -z^2 / 2 + d*z^2/p = -((1 - 2*(d/p))/2)*z^2 := by ring
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, mul_assoc,
      ← Real.exp_add, he]
    rw [integral_const_mul, integral_gaussian, inv_mul_eq_div,
      ← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
    congr 1
    have hne : 1 - 2 * (d / p) ≠ 0 := by linarith
    rw [div_div_eq_mul_div, mul_comm Real.pi, div_right_comm, div_self (by positivity), one_div]
  refine ⟨?_,h⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hd))).ne' h.symm
end SensorSquare
