import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian
open MeasureTheory ProbabilityTheory Set
namespace SensorMix

theorem overlap {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset I) (w : I → ℝ) (L : I → Ω → ℝ) (K : I → I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hi : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => L i ω * L j ω) μ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, (∫ ω, L i ω * L j ω ∂μ) ≤ K i j) :
    Integrable (fun ω => (∑ i ∈ s, w i * L i ω)^2) μ ∧
    (∫ ω, (∑ i ∈ s, w i * L i ω)^2 ∂μ) ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j := by
  let f (i j : I) (ω : Ω) := w i * w j * (L i ω * L j ω)
  have he (ω) : (∑ i ∈ s, w i * L i ω)^2 = ∑ i ∈ s, ∑ j ∈ s, f i j ω := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold f
    ring
  have hh (i) (a : i ∈ s) (j) (b : j ∈ s) : Integrable (f i j) μ :=
    (hi i a j b).const_mul _
  have hx (i) (a : i ∈ s) := integrable_finset_sum s (hh i a)
  simp only [he]
  refine ⟨integrable_finset_sum s hx, ?_⟩
  rw [integral_finset_sum s hx]
  refine Finset.sum_le_sum fun i a => ?_
  rw [integral_finset_sum s (hh i a)]
  refine Finset.sum_le_sum fun j b => ?_
  unfold f
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hk i a j b) (mul_nonneg (hw i a) (hw j b))

theorem event {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Ω → ℝ) (ρ : ℝ) (hr : 0 ≤ ρ)
    (hi : Integrable M μ) (hj : Integrable (fun ω => M ω ^ 2) μ)
    (h1 : (∫ ω, M ω ∂μ) = 1) (h2 : (∫ ω, M ω ^ 2 ∂μ) ≤ 1 + ρ^2)
    (A : Set Ω) (ha : MeasurableSet A) :
    μ.real A ≤ (∫ ω, A.indicator M ω ∂μ) + ρ := by
  let d := μ.real A - ∫ ω, A.indicator M ω ∂μ
  have hf : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator ha
  have hL := (hf.sub (hi.indicator ha)).const_mul (2*d)
  have hR := ((integrable_const (1+d^2)).sub (hi.const_mul 2)).add hj
  have hb := integral_mono hL hR (by
    intro ω
    change 2*d*(A.indicator 1 ω - A.indicator M ω) ≤
      1+d^2 - 2*M ω + M ω^2
    by_cases hw : ω ∈ A
    · simp only [indicator_of_mem hw,Pi.one_apply]
      nlinarith [sq_nonneg (1-M ω-d)]
    · simp only [indicator_of_not_mem hw]
      nlinarith [sq_nonneg (1-M ω),sq_nonneg d])
  change (∫ ω, 2*d*(A.indicator 1 ω - A.indicator M ω) ∂μ) ≤
    ∫ ω, 1+d^2 - 2*M ω + M ω^2 ∂μ at hb
  have split := integral_add ((integrable_const (1+d^2)).sub (hi.const_mul 2)) hj
  simp only [Pi.sub_apply] at split
  rw [integral_const_mul, integral_sub hf (hi.indicator ha), integral_indicator_one ha,
    split,
    ] at hb
  have split2 := integral_sub (integrable_const (1+d^2)) (hi.const_mul 2)
  rw [integral_const_mul, h1,
    integral_const, measureReal_univ_eq_one, one_smul] at split2
  rw [split2] at hb
  have hd : d^2 ≤ ρ^2 := by nlinarith [show 2*d*d ≤ 1+d^2-2*1+(1+ρ^2) from hb.trans (add_le_add_left h2 _)]
  have H := (le_abs_self d).trans ((sq_le_sq.mp hd).trans_eq (abs_of_nonneg hr))
  exact sub_le_iff_le_add'.mp H

theorem transfer {Ω H I : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Measure H) (obs : H → Ω)
    (s : Finset I) (w : I → ℝ) (L : I → Ω → ℝ) (K : I → I → ℝ) (ρ : ℝ)
    (hr : 0 ≤ ρ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : (∑ i ∈ s, w i) = 1)
    (hi : ∀ i ∈ s, Integrable (L i) μ) (h1 : ∀ i ∈ s, (∫ ω, L i ω ∂μ) = 1)
    (hj : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => L i ω * L j ω) μ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, (∫ ω, L i ω * L j ω ∂μ) ≤ K i j)
    (hb : (∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j) ≤ 1 + ρ^2)
    (he : ∀ A : Set Ω, MeasurableSet A → η.real (obs ⁻¹' A) =
      ∫ ω, A.indicator (fun a => ∑ i ∈ s, w i * L i a) ω ∂μ)
    (A : Set Ω) (ha : MeasurableSet A) :
    μ.real A ≤ η.real (obs ⁻¹' A) + ρ := by
  rw [he A ha]
  obtain ⟨hI,hK⟩ := overlap μ s w L K hw hj hk
  have hh (i) (a : i ∈ s) := (hi i a).const_mul (w i)
  apply event μ _ ρ hr (integrable_finset_sum s hh) hI _ (hK.trans hb) A ha
  rw [integral_finset_sum s hh, ← hs]
  refine Finset.sum_congr rfl fun i a => ?_
  rw [integral_const_mul, h1 i a, mul_one]
end SensorMix
