import Products
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory
namespace HtMoment

theorem major (p y : ℝ) (hp : 1 < p) (hy : 0 ≤ y) :
    max (1 - (p/(p-1))*y) 0 ≤ 1 - (p/(p-1))*y + (1/(p-1))*y^p := by
  have hd : 0 < p-1 := sub_pos.mpr hp
  have h := one_add_mul_self_le_rpow_one_add (s := y-1) (by linarith) hp.le
  rw [show 1+(y-1) = y by ring] at h
  apply max_le
  · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg zero_le_one hd.le) (Real.rpow_nonneg hy _))
  · field_simp
    exact div_nonneg (by linarith) hd.le

private theorem bnd (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    max (1-c*x) 0 ≤ 1 :=
  max_le (sub_le_self _ (mul_nonneg hc hx)) zero_le_one

private theorem int01 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hm : Measurable Y)
    (h0 : ∀ ω, 0 ≤ Y ω) (h1 : ∀ ω, Y ω ≤ 1) : Integrable Y μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
  exact h1 ω

theorem factor {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (p m : ℝ)
    (hp : 1 < p) (hm : Measurable Y) (hy : ∀ ω, 0 ≤ Y ω) (hi : Integrable Y μ)
    (hip : Integrable (fun ω => Y ω ^ p) μ) (he : (∫ ω, Y ω ∂μ) = m)
    (hu : (∫ ω, Y ω ^ p ∂μ) ≤ m) :
    (∫ ω, max (1 - (p/(p-1))*Y ω) 0 ∂μ) ≤ 1-m := by
  have hd := sub_pos.mpr hp
  let c := p/(p-1)
  have hc : 0 ≤ c := div_nonneg (by linarith) hd.le
  have hj : Integrable (fun ω => max (1-c*Y ω) 0) μ :=
    int01 (by fun_prop) (fun _ => le_max_right _ _) (fun ω => bnd _ c (hy ω) hc)
  have h1 : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const 1
  have hl := h1.sub' (hi.const_mul c)
  have hr := hip.const_mul (1/(p-1))
  calc
    _ ≤ ∫ ω, 1-c*Y ω+(1/(p-1))*Y ω^p ∂μ :=
      integral_mono hj (hl.add hr) (fun ω => major _ _ hp (hy ω))
    _ = 1-c*m+(1/(p-1))*(∫ ω, Y ω ^ p ∂μ) := by
      rw [integral_add hl hr, integral_sub h1 (hi.const_mul c), integral_const,
        measureReal_univ_eq_one, one_smul, integral_const_mul, integral_const_mul, he]
    _ ≤ 1-c*m+(1/(p-1))*m :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (div_nonneg zero_le_one hd.le))
    _ = 1-m := by dsimp [c]; field_simp; ring

private theorem hinge_prod {k : ℕ} (X : Fin k → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hx : ∀ i, 0 ≤ X i) (s : Finset (Fin k)) :
    max (1-c*(∑ i ∈ s, X i)) 0 ≤ ∏ i ∈ s, max (1-c*X i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 := Finset.sum_nonneg (s := s) (fun i _ => hx i)
    have h := le_max_left (1-c*∑ i ∈ s, X i) (0:ℝ) |>.trans ih
    have hnon := le_trans (le_max_right _ _) ih
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (1-c*X a) (0:ℝ)) hnon
    have h3 := mul_le_mul_of_nonneg_left hnon (le_max_right (1-c*X a) 0)
    refine max_le ?_ (by simpa using h3)
    by_cases hz : 0 ≤ 1-c*X a
    · have h4 := mul_le_mul_of_nonneg_left h hz
      have h5 := mul_nonneg (mul_nonneg hc (hx a)) (mul_nonneg hc h0)
      linarith
    · linarith [mul_nonneg hc h0, show 0 ≤ max (1-c*X a) 0 *
        (∏ i ∈ s, max (1-c*X i) 0) by simpa using h3]

theorem hinge {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (X : Fin k → Ω → ℝ) (p m : ℝ)
    (hp : 1 < p) (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hx : ∀ i ω, 0 ≤ X i ω) (hi : ∀ i, Integrable (X i) μ)
    (hip : ∀ i, Integrable (fun ω => X i ω ^ p) μ)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = m) (hu : ∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ m) :
    (∫ ω, max (1 - (p/(p-1))*(∑ i, X i ω)) 0 ∂μ) ≤ (1-m)^k := by
  let c := p/(p-1)
  have hc : 0 ≤ c := div_nonneg (by linarith) (sub_pos.mpr hp).le
  let F : Fin k → Ω → ℝ := fun i ω => max (1-c*X i ω) 0
  have hfm : ∀ i, Measurable (F i) := by intro i; unfold F; fun_prop
  have hf0 : ∀ i ω, 0 ≤ F i ω := fun i ω => le_max_right _ _
  have hf1 : ∀ i ω, F i ω ≤ 1 := fun i ω => bnd _ c (hx i ω) hc
  have hf : iIndepFun F μ := hind.comp
    (γ := fun _ => ℝ) (fun _ x => max (1-c*x) 0) (by intro i; fun_prop)
  have hi1 := HtProd.product μ F (1-m) hf hfm
    (fun i => int01 (hfm i) (hf0 i) (hf1 i)) hf0
    (fun i => factor μ (X i) p m hp (hm i) (hx i) (hi i) (hip i) (he i) (hu i))
  refine le_trans (integral_mono ?_ ?_ (fun ω =>
    hinge_prod (fun i => X i ω) c hc (fun i => hx i ω) Finset.univ)) hi1
  · exact int01 (by fun_prop) (fun _ => le_max_right _ _)
      (fun ω => bnd _ _ (Finset.sum_nonneg (fun i _ => hx i ω)) hc)
  · refine int01 (by fun_prop) (fun ω => Finset.prod_nonneg (fun i _ => hf0 i ω)) ?_
    intro ω
    have h := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hf0 i ω) (fun i _ => hf1 i ω)
    simpa using h

theorem failure {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (X : Fin k → Ω → ℝ) (p m α : ℝ)
    (hp : 1 < p) (ha : 0 < α) (_hs : (1-m)^k < α)
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (hx : ∀ i ω, 0 ≤ X i ω)
    (hi : ∀ i, Integrable (X i) μ) (hip : ∀ i, Integrable (fun ω => X i ω ^ p) μ)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = m) (hu : ∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ m) :
    μ.real {ω | (p/(p-1))*(∑ i, X i ω) < 1 - (1-m)^k/α} ≤ α := by
  let c := p/(p-1)
  let Y : Ω → ℝ := fun ω => max (1-c*(∑ i, X i ω)) 0
  have hc : 0 ≤ c := div_nonneg (by linarith) (sub_pos.mpr hp).le
  have h0 : 0 ≤ Y := fun _ => le_max_right _ _
  have hj : Integrable Y μ := int01 (by unfold Y; fun_prop) h0
    (fun ω => bnd _ _ (Finset.sum_nonneg (fun i _ => hx i ω)) hc)
  have hr : (∫ ω, Y ω ∂μ) ≤ (1-m)^k := hinge μ X p m hp hind hm hx hi hip he hu
  rcases (integral_nonneg h0).trans hr |>.eq_or_lt with hz|hz
  · have hn := (integral_eq_zero_iff_of_nonneg h0 hj).mp
      (le_antisymm (hr.trans hz.ge) (integral_nonneg h0))
    have hz0 : μ {ω | (p/(p-1))*(∑ i, X i ω) < 1 - (1-m)^k/α} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hn)
      intro ω hw hω
      change c*(∑ i, X i ω) < 1 - (1-m)^k/α at hw
      change max (1-c*(∑ i, X i ω)) (0:ℝ) = 0 at hω
      rw [← hz, zero_div] at hw
      linarith [le_max_left (1-c*(∑ i, X i ω)) (0:ℝ)]
    rw [measureReal_def, hz0, ENNReal.toReal_zero]
    exact ha.le
  · have hmark := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall h0) hj ((1-m)^k/α)
    have hmle : μ.real {ω | (1-m)^k/α ≤ Y ω} ≤ α := by
      exact le_of_mul_le_mul_left ((hmark.trans hr).trans (div_mul_cancel₀ _ ha.ne').symm.le)
        (div_pos hz ha)
    refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hmle
    intro ω hw
    change c*(∑ i, X i ω) < 1 - (1-m)^k/α at hw
    exact le_trans (by linarith : (1-m)^k/α ≤ 1-c*(∑ i, X i ω)) (le_max_left _ _)
end HtMoment
