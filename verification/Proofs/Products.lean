import Quadratic
import Mathlib.Probability.Variance

open MeasureTheory ProbabilityTheory
namespace HtProd

/-- Under independence, individual nonnegative means bounded by q give
the corresponding product bound. No identical-law condition is needed. -/
theorem product {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (X : Fin k → Ω → ℝ) (q : ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (hx : ∀ i, Integrable (X i) μ)
    (hn : ∀ i ω, 0 ≤ X i ω) (hq : ∀ i, (∫ ω, X i ω ∂μ) ≤ q) :
    (∫ ω, ∏ i, X i ω ∂μ) ≤ q^k := by
  have hf (s : Finset (Fin k)) :
      Integrable (∏ i ∈ s, X i) μ ∧
      integral μ (∏ i ∈ s, X i) = ∏ i ∈ s, integral μ (X i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      change Integrable (fun _ : Ω => (1 : ℝ)) μ ∧ (∫ _ : Ω, (1 : ℝ) ∂μ) = 1
      exact ⟨integrable_const _, by simp⟩
    | @insert i s hni ih =>
      have hi' := (hi.indepFun_finset_prod_of_not_mem hm hni).symm
      rw [Finset.prod_insert hni, Finset.prod_insert hni]
      refine ⟨hi'.integrable_mul (hx i) ih.1, ?_⟩
      rw [hi'.integral_mul_of_integrable (hx i) ih.1, ih.2]
  calc
    _ = integral μ (∏ i, X i) := by simp only [← Finset.prod_apply]
    _ = ∏ i, integral μ (X i) := (hf Finset.univ).2
    _ ≤ ∏ _i : Fin k, q :=
      Finset.prod_le_prod (fun i _ => integral_nonneg (hn i)) (fun i _ => hq i)
    _ = q^k := by simp

/-- Apply the Laplace bound to the independent transforms and Markov's
inequality to their product. The event includes equality at the threshold. -/
theorem chernoff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (X : Fin k → Ω → ℝ) (t K z : ℝ)
    (hK : 0 < K) (ht : 0 ≤ t) (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hn : ∀ i ω, 0 ≤ X i ω) (hx : ∀ i, Integrable (X i) μ)
    (hy : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (h1 : ∀ i, (∫ ω, X i ω ∂μ) = 1) (h2 : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ K) :
    Real.exp (-t*z) * μ.real {ω | (∑ i, X i ω) ≤ z} ≤
      (1 - (1-Real.exp (-t*K))/K)^k := by
  let Y : Fin k → Ω → ℝ := fun i ω => Real.exp (-t * X i ω)
  have hiY : iIndepFun Y μ :=
    hi.comp (γ := fun _ => ℝ) (fun _ x => Real.exp (-t * x))
      (fun _ => (measurable_id'.const_mul (-t)).exp)
  have hmY (i) : Measurable (Y i) := ((hm i).const_mul (-t)).exp
  have hnY (i ω) : 0 ≤ Y i ω := (Real.exp_pos _).le
  have huY (i ω) : Y i ω ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hn i ω))
  have hc : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hyY (i) : Integrable (Y i) μ := by
    apply hc.mono' (hmY i).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnY i ω)]
      exact huY i ω
  let P : Ω → ℝ := fun ω => ∏ i, Y i ω
  have hp (ω) : 0 ≤ P ω := Finset.prod_nonneg (fun i _ => hnY i ω)
  have hint : Integrable P μ := by
    have hmP : Measurable P := Finset.measurable_prod Finset.univ (fun i _ => hmY i)
    apply hc.mono' hmP.aestronglyMeasurable
    refine Filter.Eventually.of_forall ?_
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hp ω)]
    exact Finset.prod_le_one (fun i _ => hnY i ω) (fun i _ => huY i ω)
  calc
    _ ≤ Real.exp (-t*z) * μ.real {ω | Real.exp (-t*z) ≤ P ω} := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine measureReal_mono ?_
      intro ω h
      change Real.exp (-t*z) ≤ ∏ i, Real.exp (-t * X i ω)
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht))
    _ ≤ ∫ ω, P ω ∂μ := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall hp) hint _
    _ ≤ _ := product μ Y _ hiY hmY hyY hnY
      (fun i => HtQuad.laplace μ (X i) t K hK ht (hn i) (hx i) (hy i) (h1 i) (h2 i))

end HtProd
