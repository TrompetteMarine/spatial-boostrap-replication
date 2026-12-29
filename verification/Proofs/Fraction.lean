import Mathlib.Probability.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory
namespace SensorFraction

theorem meanMoment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (m ν K : ℝ) (hm : 0 < m)
    (hi : (∫ ω, |X ω| ^ ν ∂μ) ≤ 2*m*K^ν) :
    (∫ ω, |X ω / m| ^ ν ∂μ) ≤ 2*K^ν / m ^ (ν-1) := by
  simp_rw [abs_div, abs_of_pos hm, Real.div_rpow (abs_nonneg _) hm.le]
  rw [integral_div, Real.rpow_sub hm, Real.rpow_one]
  apply (div_le_div_of_nonneg_right hi (Real.rpow_pos_of_pos hm ν).le).trans
  rw [div_div_eq_mul_div]
  exact le_of_eq (by ring)

theorem markov {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (ν r δ : ℝ) (hv : 0 < ν) (hr : 0 < r)
    (hi : Integrable (fun ω => |A ω| ^ ν) μ)
    (hb : (∫ ω, |A ω| ^ ν ∂μ) ≤ r^ν * δ) :
    μ.real {ω | r < |A ω|} ≤ δ := by
  have hp := Real.rpow_pos_of_pos hr ν
  apply le_of_mul_le_mul_left _ hp
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg (A ω)) ν) hi (r^ν)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hp.le).trans (h.trans hb)
  intro ω hω
  exact Real.rpow_le_rpow hr.le (le_of_lt hω) hv.le

theorem block {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (m p l ν t K : ℝ)
    (hm : 0 < m) (hp : 0 < p) (hl : 0 < l) (hn : m ≤ 2*p*l)
    (hv : 1 < ν) (he : ν ≤ 2) (ht : 0 < t) (hk : 0 < K)
    (hi : Integrable (fun ω => |A ω| ^ ν) μ)
    (hb : (∫ ω, |A ω| ^ ν ∂μ) ≤ 2*K^ν / l^(ν-1)) :
    μ.real {ω | t * (K * (p/m)^(1-1/ν)) < |A ω|} ≤ 4 / t^ν := by
  have hν : 0 < ν := by linarith
  apply markov μ A ν _ _ hν (by positivity) hi
  have h1 : 1/l ≤ 2*(p/m) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hl hm,one_mul]
    exact hn
  have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ ν-1 by linarith)
  rw [Real.div_rpow (by norm_num) hl.le,Real.one_rpow,Real.mul_rpow (by norm_num) (by positivity)] at h2
  have h3 := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num)
    (show ν-1 ≤ 1 by linarith)
  rw [Real.rpow_one] at h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have ha : (1-1/ν)*ν = ν-1 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hν.ne']
  refine hb.trans ?_
  rw [Real.mul_rpow ht.le (by positivity),Real.mul_rpow hk.le (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ p/m),ha]
  calc
    _ = (2*K^ν) * (1/l^(ν-1)) := by ring
    _ ≤ (2*K^ν) * (2*(p/m)^(ν-1)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by
      have hh := Real.rpow_pos_of_pos ht ν
      field_simp
      <;> ring

theorem radius {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (m ν η K : ℝ)
    (hm : 0 < m) (hv : 1 < ν) (he : 0 < η) (hk : 0 < K)
    (hi : Integrable (fun ω => |A ω| ^ ν) μ)
    (hb : (∫ ω, |A ω| ^ ν ∂μ) ≤ 2*K^ν / m^(ν-1)) :
    μ.real {ω | (2/η)^(1/ν) * K / m^(1-1/ν) < |A ω|} ≤ η := by
  have hν : 0 < ν := by linarith
  apply markov μ A ν _ _ hν (by positivity) hi
  have ha : (1-1/ν)*ν = ν-1 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hν.ne']
  refine hb.trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) hk.le,
    ← Real.rpow_mul hm.le,ha,← Real.rpow_mul (by positivity : 0 ≤ 2/η),
    div_mul_cancel₀ _ hν.ne', Real.rpow_one]
  field_simp
  ring
end SensorFraction
