import Mathlib.Probability.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory
namespace PairAudit

theorem scale {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {j : ℕ} (D : Fin j → Ω → ℝ) (u q l β : ℝ)
    (hu : 0 < u) (hi : iIndepFun D μ) (hm : ∀ i, Measurable (D i))
    (hn : ∀ i ω, 0 ≤ D i ω) (hl : ∀ i, (∫ ω, Real.exp (-u * D i ω) ∂μ) ≤ l)
    (hb : l^j ≤ Real.exp (-u*(j*q))*β) :
    μ.real {ω | (∑ i, D i ω) ≤ (j:ℝ)*q} ≤ β := by
  let X : Fin j → Ω → ℝ := fun i ω => Real.exp (-u * D i ω)
  have ih : iIndepFun X μ :=
    hi.comp (γ := fun _ => ℝ) (fun _ x => Real.exp (-u * x))
      (fun _ => (measurable_id'.const_mul (-u)).exp)
  have hmX (i) : Measurable (X i) := ((hm i).const_mul (-u)).exp
  have hnX (i ω) : 0 ≤ X i ω := (Real.exp_pos _).le
  have hx (i) : Integrable (X i) μ := by
    have hc : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
    apply hc.mono' (hmX i).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnX i ω)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) (hn i ω))
  -- The product proof uses the I008 independence induction.
  have hf (s : Finset (Fin j)) :
      Integrable (∏ i ∈ s, X i) μ ∧
      integral μ (∏ i ∈ s, X i) = ∏ i ∈ s, integral μ (X i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      change Integrable (fun _ : Ω => (1 : ℝ)) μ ∧ (∫ _ : Ω, (1 : ℝ) ∂μ) = 1
      exact ⟨integrable_const _, by simp⟩
    | @insert i s hni hrec =>
      have hi' := (ih.indepFun_finset_prod_of_not_mem hmX hni).symm
      rw [Finset.prod_insert hni, Finset.prod_insert hni]
      refine ⟨hi'.integrable_mul (hx i) hrec.1, ?_⟩
      rw [hi'.integral_mul_of_integrable (hx i) hrec.1, hrec.2]
  let P := ∏ i, X i
  have hp (ω) : 0 ≤ P ω := by
    simp only [P,Finset.prod_apply]
    exact Finset.prod_nonneg (fun i _ => hnX i ω)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-u*(j*q)))
  calc
    _ ≤ Real.exp (-u*(j*q)) * μ.real {ω | Real.exp (-u*(j*q)) ≤ P ω} := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine measureReal_mono ?_
      intro ω h
      change Real.exp _ ≤ P ω
      simp only [P,Finset.prod_apply,X,← Real.exp_sum,← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hu.le))
    _ ≤ integral μ P := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall hp) (hf Finset.univ).1 _
    _ = ∏ i, integral μ (X i) := (hf Finset.univ).2
    _ ≤ ∏ _i : Fin j, l := Finset.prod_le_prod
      (fun i _ => integral_nonneg (hnX i)) (fun i _ => hl i)
    _ = l^j := by simp
    _ ≤ _ := hb

theorem cover {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {j : ℕ} (D : Fin j → Ω → ℝ)
    (U : Ω → ℝ) (u q l β F c θ : ℝ) (hj : 0 < j) (hu : 0 < u) (hq : 0 < q)
    (hf : 0 ≤ F) (hc : 0 ≤ c) (hi : iIndepFun D μ) (hm : ∀ i, Measurable (D i))
    (hn : ∀ i ω, 0 ≤ D i ω) (hl : ∀ i, (∫ ω, Real.exp (-u * D i ω) ∂μ) ≤ l)
    (hb : l^j ≤ Real.exp (-u*(j*q))*β) (hmn : μ.real {ω | c*F < |U ω - θ|} ≤ β) :
    μ.real {ω | c*F * Real.sqrt ((∑ i, D i ω) / ((j:ℝ)*q)) < |U ω - θ|} ≤ 2*β := by
  have hlw := scale μ D u q l β hu hi hm hn hl hb
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hlw hmn))
  intro ω h
  change (∑ i, D i ω) ≤ (j:ℝ)*q ∨ c*F < |U ω - θ|
  apply or_iff_not_imp_left.mpr
  intro hh
  have hs : 1 ≤ Real.sqrt ((∑ i, D i ω) / ((j:ℝ)*q)) :=
    Real.one_le_sqrt.mpr ((one_le_div (by positivity)).mpr (lt_of_not_ge hh).le)
  exact lt_of_le_of_lt (le_mul_of_one_le_right (mul_nonneg hc hf) hs) h

theorem meanRadius {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {j : ℕ} (D : Fin j → Ω → ℝ) (b : ℝ)
    (hj : 0 < j) (hb : 0 ≤ b) (hi : ∀ i, Integrable (D i) μ)
    (hn : ∀ i ω, 0 ≤ D i ω) (hm : ∀ i, (∫ ω, D i ω ∂μ) = 1) :
    (∫ ω, b * Real.sqrt ((∑ i, D i ω) / (j:ℝ)) ∂μ) ≤ b := by
  let A (ω : Ω) := (∑ i, D i ω) / (j:ℝ)
  have ha : Integrable A μ := (integrable_finset_sum _ (fun i _ => hi i)).div_const _
  have hnA (ω) : 0 ≤ A ω := div_nonneg
    (Finset.sum_nonneg fun i _ => hn i ω) (Nat.cast_nonneg _)
  have he : (∫ ω, A ω ∂μ) = 1 := by
    dsimp [A]
    rw [integral_div,integral_finset_sum _ (fun i _ => hi i)]
    simp [hm,ne_of_gt hj]
  have hmaj (ω) : Real.sqrt (A ω) ≤ (A ω + 1)/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [hnA ω,sq_nonneg (A ω - 1)]
  have hg : Integrable (fun ω => (A ω+1)/2) μ := (ha.add (integrable_const 1)).div_const _
  have hf : Integrable (fun ω => Real.sqrt (A ω)) μ := by
    apply hg.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hmaj ω
  have hbound := integral_mono hf hg hmaj
  rw [integral_div, integral_add ha (integrable_const (1:ℝ)), he, integral_const,
    measureReal_univ_eq_one, one_smul] at hbound
  rw [integral_const_mul]
  apply mul_le_of_le_one_right hb
  exact hbound.trans (by norm_num)
end PairAudit
