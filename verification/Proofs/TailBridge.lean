import Moment
import Length
import Boundary
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith

/-! Probability bridges for the normalized experiment of I013, pp. 10–11.
Here Xᵢ = Wᵢ / (B θ), m = 1/B, p = ν and A = d S⁺ / (B θ).
The randomizer is an independent Lebesgue draw restricted to (0,1).
All indicators and expected lengths refer to the displayed data laws. -/

open MeasureTheory ProbabilityTheory Set
namespace TailBridge
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Equality case of Theorem 2. Integrate the actual event that the randomized
upper endpoint is too small. The endpoint is θ A / v with v in (0,1). -/
theorem uniformHinge (A : Ω → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hm : Measurable A) (hn : ∀ ω, 0 ≤ A ω) :
    (μ.prod (volume.restrict (Ioo (0:ℝ) 1))).real
      {z | θ * A z.1 / z.2 < θ} = ∫ ω, max (1 - A ω) 0 ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let E : Set (Ω × ℝ) := {z | θ * A z.1 / z.2 < θ}
  have he : MeasurableSet E := measurableSet_lt
    ((measurable_const.mul (hm.comp measurable_fst)).div measurable_snd) measurable_const
  have hf : Integrable (E.indicator 1 : Ω × ℝ → ℝ) (μ.prod ν) :=
    (integrable_const 1).indicator he
  change (μ.prod ν).real E = _
  rw [← integral_indicator_one he, integral_prod _ hf]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro ω
  let S : Set ℝ := {v | θ * A ω / v < θ}
  have hs : MeasurableSet S := measurableSet_lt
    (measurable_const.div measurable_id') measurable_const
  have heq : S ∩ Ioo (0:ℝ) 1 = Ioo (A ω) 1 := by
    ext v
    change (θ * A ω / v < θ ∧ 0 < v ∧ v < 1) ↔ A ω < v ∧ v < 1
    constructor
    · rintro ⟨hl, hv, hv'⟩
      exact ⟨lt_of_mul_lt_mul_left ((div_lt_iff₀ hv).mp hl) hθ.le, hv'⟩
    · rintro ⟨hl, hv⟩
      have hv0 := (hn ω).trans_lt hl
      exact ⟨(div_lt_iff₀ hv0).mpr (mul_lt_mul_of_pos_left hl hθ), hv0, hv⟩
  change (∫ v, S.indicator 1 v ∂ν) = _
  rw [integral_indicator_one hs, show ν = volume.restrict (Ioo (0:ℝ) 1) from rfl,
    measureReal_restrict_apply hs, heq, Real.volume_real_Ioo]

/-- Integrating a *continuum* of coverage events under a common reference
law lower-bounds the expected length. No restriction α < 1/2 is required. -/
theorem segment (l u : Ω → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hl : Measurable l) (hu : Measurable u)
    (hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (hc : ∀ t ∈ Ioc a b, c ≤ μ.real {ω | l ω ≤ t ∧ t ≤ u ω}) :
    (b-a)*c ≤ ∫ ω, max (u ω - l ω) 0 ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let E : Set (ℝ × Ω) := {p | l p.2 ≤ p.1 ∧ p.1 ≤ u p.2}
  have he : MeasurableSet E :=
    (measurableSet_le (hl.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (hu.comp measurable_snd))
  let f : ℝ → Ω → ℝ := fun t ω => E.indicator 1 (t, ω)
  have hf : Integrable (Function.uncurry f) (ν.prod μ) :=
    (integrable_const (1 : ℝ)).indicator he
  have hlower (t : ℝ) (ht : t ∈ Ioc a b) : c ≤ ∫ ω, f t ω ∂μ := by
    change c ≤ ∫ ω, ({w | l w ≤ t ∧ t ≤ u w} : Set Ω).indicator 1 ω ∂μ
    have hw : MeasurableSet {w | l w ≤ t ∧ t ≤ u w} :=
      (measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const hu)
    rw [integral_indicator_one hw]
    exact hc t ht
  have hupper (ω : Ω) : (∫ t, f t ω ∂ν) ≤ max (u ω - l ω) 0 := by
    change (∫ t, (Icc (l ω) (u ω)).indicator 1 t ∂ν) ≤ _
    rw [integral_indicator_one measurableSet_Icc, ← Real.volume_real_Icc]
    dsimp [ν]
    rw [measureReal_restrict_apply measurableSet_Icc]
    exact measureReal_mono inter_subset_left measure_Icc_lt_top.ne
  calc
    _ = ∫ _ : ℝ, c ∂ν := by
      dsimp [ν]
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
    _ ≤ ∫ t, ∫ ω, f t ω ∂μ ∂ν := by
      refine integral_mono_ae (integrable_const _) hf.integral_prod_left ?_
      exact (ae_restrict_mem measurableSet_Ioc).mono hlower
    _ = ∫ ω, ∫ t, f t ω ∂ν ∂μ := integral_integral_swap hf
    _ ≤ _ := integral_mono hf.integral_prod_right hi hupper

/-- If the coupled interval differs from the reference interval with probability
at most η for every alternative, integrate its transferred coverage. The family
of alternative endpoints need only be measurable separately for each t. -/
theorem coupledSegment (l u : Ω → ℝ) (a b α η : ℝ) (hab : a ≤ b)
    (hl : Measurable l) (hu : Measurable u)
    (hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (hc : ∀ t ∈ Ioc a b, ∃ l' u' : Ω → ℝ,
      1-α ≤ μ.real {ω | l' ω ≤ t ∧ t ≤ u' ω} ∧
      μ.real {ω | l ω ≠ l' ω ∨ u ω ≠ u' ω} ≤ η) :
    (b-a)*(1-α-η) ≤ ∫ ω, max (u ω - l ω) 0 ∂μ := by
  refine segment μ l u a b _ hab hl hu hi ?_
  intro t ht
  obtain ⟨l',u',hc',hd⟩ := hc t ht
  let S := {ω | l ω ≤ t ∧ t ≤ u ω}
  let D := {ω | l ω ≠ l' ω ∨ u ω ≠ u' ω}
  have hsub : {ω | l' ω ≤ t ∧ t ≤ u' ω} ⊆ S ∪ D := by
    intro ω hw
    by_cases h : ω ∈ D
    · exact Or.inr h
    · change ¬(l ω ≠ l' ω ∨ u ω ≠ u' ω) at h
      push_neg at h
      exact Or.inl ⟨h.1.le.trans hw.1, hw.2.trans h.2.ge⟩
  have hx := hc'.trans ((measureReal_mono hsub (measure_ne_top μ _)).trans
    (measureReal_union_le S D))
  exact sub_le_iff_le_add.mpr (hx.trans (add_le_add le_rfl hd))


/-- Theorem 2 with slack. A dominates the normalized independent-field sum.
Thus even observable *upper bounds* suffice. The confidence interval has
lower endpoint zero, integrable upper endpoint, and error at most α. -/
theorem strictUpper {j : ℕ} (X : Fin j → Ω → ℝ) (A : Ω → ℝ) (p m α θ : ℝ)
    (hp : 1 < p) (ha : 0 < α) (hs : (1-m)^j < α) (hθ : 0 < θ)
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (hx : ∀ i ω, 0 ≤ X i ω)
    (hi : ∀ i, Integrable (X i) μ) (hip : ∀ i, Integrable (fun ω => X i ω ^ p) μ)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = m) (hu : ∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ m)
    (hA : ∀ ω, p/(p-1) * (∑ i, X i ω) ≤ A ω) (hAi : Integrable A μ) :
    Integrable (fun ω => θ * A ω / (1-(1-m)^j/α)) μ ∧
    μ.real {ω | θ * A ω / (1-(1-m)^j/α) < θ} ≤ α := by
  refine ⟨(hAi.const_mul θ).div_const _, ?_⟩
  have hd : 0 < 1-(1-m)^j/α := sub_pos.mpr ((div_lt_one ha).mpr hs)
  have hc := HtMoment.failure μ X p m α hp ha hs hind hm hx hi hip he hu
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hc
  intro ω h
  change θ * A ω / (1-(1-m)^j/α) < θ at h
  exact (hA ω).trans_lt (lt_of_mul_lt_mul_left ((div_lt_iff₀ hd).mp h) hθ.le)

/-- The randomized theorem directly for the independent uniform measure.
At equality the right side is the prescribed level α. -/
theorem randomizedUpper {j : ℕ} (X : Fin j → Ω → ℝ) (A : Ω → ℝ) (p m θ : ℝ)
    (hp : 1 < p) (hθ : 0 < θ)
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (hx : ∀ i ω, 0 ≤ X i ω)
    (hi : ∀ i, Integrable (X i) μ) (hip : ∀ i, Integrable (fun ω => X i ω ^ p) μ)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = m) (hu : ∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ m)
    (hA : ∀ ω, p/(p-1) * (∑ i, X i ω) ≤ A ω) (hAm : Measurable A) :
    (μ.prod (volume.restrict (Ioo (0:ℝ) 1))).real
      {z | θ * A z.1 / z.2 < θ} ≤ (1-m)^j := by
  let V := fun ω => p/(p-1) * (∑ i, X i ω)
  have hVm : Measurable V := by unfold V; fun_prop
  have hn : ∀ ω, 0 ≤ V ω := fun ω => mul_nonneg
    (div_nonneg (by linarith) (sub_pos.mpr hp).le)
    (Finset.sum_nonneg fun i _ => hx i ω)
  have hAn : ∀ ω, 0 ≤ A ω := fun ω => (hn ω).trans (hA ω)
  rw [uniformHinge μ A θ hθ hAm hAn]
  have hiH (f : Ω → ℝ) (hf : Measurable f) (hnf : ∀ ω, 0 ≤ f ω) :
      Integrable (fun ω => max (1-f ω) 0) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono'
      (show Measurable (fun ω => max (1-f ω) 0) from by fun_prop).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (hnf ω)) zero_le_one
  have hc := HtMoment.hinge μ X p m hp hind hm hx hi hip he hu
  refine le_trans (integral_mono (hiH A hAm hAn) (hiH V hVm hn) ?_) hc
  intro ω
  exact max_le_max (sub_le_sub_left (hA ω) 1) le_rfl

/-- The probability space of the j independent uniforms used to draw
the low/high atoms. The reporting randomness follows the independent μ. -/
noncomputable def trials (j : ℕ) : Measure (Fin j → ℝ) :=
  Measure.pi (fun _ : Fin j => volume.restrict (Ioo (0:ℝ) 1))

instance trialsProbability (j : ℕ) : IsProbabilityMeasure (trials j) := by
  haveI : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) := by
    constructor
    simp [Real.volume_Ioo]
  unfold trials
  infer_instance

/-- Exact probability of all j low draws. -/
theorem allLow (j : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    (trials j).real (Set.pi univ (fun _ => Ioo 0 r)) = r^j := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have h : (volume.restrict (Ioo (0:ℝ) 1)) (Ioo 0 r) = ENNReal.ofReal r := by
    rw [Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo, sup_idem,
      inf_eq_left.mpr hr'.le, Real.volume_Ioo, sub_zero]
  unfold trials
  rw [measureReal_def, Measure.pi_pi]
  simp [h, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]

/-- At or below the threshold every honest randomized interval has infinite
expected length at the constant population. On each alternative, the only
observational premise is agreement on the all-low sample. -/
theorem impossible (l u : Ω → ℝ) (j : ℕ) (m α : ℝ)
    (hm : 0 < m) (hm' : m < 1) (hj : 0 < j) (ha : α ≤ (1-m)^j)
    (hl : Measurable l) (hu : Measurable u)
    (honest : ∀ t : ℝ, 1 < t → ∃ l' u' : (Fin j → ℝ) × Ω → ℝ,
      ((trials j).prod μ).real {z | ¬ (l' z ≤ t ∧ t ≤ u' z)} ≤ α ∧
      ∀ v ∈ Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t))), ∀ ω,
        l' (v,ω) = l ω ∧ u' (v,ω) = u ω) :
    ¬ Integrable (fun ω => max (u ω - l ω) 0) μ := by
  apply HtLength.infinite μ l u m hm hl hu
  intro t ht
  obtain ⟨l',u',hc,hagree⟩ := honest t ht
  obtain ⟨hr, hr', _⟩ := HtBoundary.twoPoint m t 2 hm hm' ht one_lt_two
  let L := Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t)))
  let C := {ω | l ω ≤ t ∧ t ≤ u ω}
  have hC : MeasurableSet C :=
    (measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const hu)
  have hsub : L ×ˢ Cᶜ ⊆ {z | ¬ (l' z ≤ t ∧ t ≤ u' z)} := by
    rintro ⟨v,ω⟩ ⟨hv,hw⟩
    obtain ⟨h1,h2⟩ := hagree v hv ω
    change ¬ (l' (v,ω) ≤ t ∧ t ≤ u' (v,ω))
    rw [h1,h2]
    exact hw
  have hb := (measureReal_mono hsub (measure_ne_top ((trials j).prod μ) _)).trans (hc.trans ha)
  have hL : (trials j).real L = ((1-m)/(1-m/t))^j := allLow j _ hr hr'
  rw [measureReal_prod_prod, hL, measureReal_compl hC, measureReal_univ_eq_one] at hb
  exact HtBoundary.length m t (μ.real C) j hm hm' ht hj hb


/-- Theorem 3 lower bound. Parameterize the alternatives by v in (0,1].
Each of the h informative draws can upset the coupling with probability at
most e. Nothing is assumed about dependence among these failure events. -/
theorem rareDrawLower (l u : Ω → ℝ) (h : ℕ) (e M α : ℝ)
    (he : 0 < e) (he' : e < 1) (hM : 0 < M)
    (hl : Measurable l) (hu : Measurable u)
    (hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (hc : ∀ v ∈ Ioc (0:ℝ) 1, ∃ (l' u' : Ω → ℝ) (D : Fin h → Set Ω),
      1-α ≤ μ.real {ω | l' ω ≤ 1-e+v*(e*M) ∧ 1-e+v*(e*M) ≤ u' ω} ∧
      (∀ i, μ.real (D i) ≤ e) ∧
      (∀ ω, (∀ i, ω ∉ D i) → l ω = l' ω ∧ u ω = u' ω)) :
    (e*M)*(1-α-h*e)/(1-e) ≤ (∫ ω, max (u ω - l ω) 0 ∂μ)/(1-e) := by
  have hp := mul_pos he hM
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr he').le
  have hpart : ∀ t ∈ Ioc (1-e) (1-e+e*M), ∃ l' u' : Ω → ℝ,
      1-α ≤ μ.real {ω | l' ω ≤ t ∧ t ≤ u' ω} ∧
      μ.real {ω | l ω ≠ l' ω ∨ u ω ≠ u' ω} ≤ h*e := by
    intro t ht
    let v := (t-(1-e))/(e*M)
    have hv : v ∈ Ioc (0:ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr ht.1) hp, (div_le_one hp).mpr (by linarith [ht.2])⟩
    obtain ⟨l',u',D,hcov,hD,heq⟩ := hc v hv
    have htv : 1-e+v*(e*M) = t := by
      unfold v
      rw [div_mul_cancel₀ _ hp.ne']
      ring
    rw [htv] at hcov
    refine ⟨l', u', hcov, ?_⟩
    have hsub : {ω | l ω ≠ l' ω ∨ u ω ≠ u' ω} ⊆ ⋃ i, D i := by
      intro ω hw
      by_contra hn
      obtain ⟨h1,h2⟩ := heq ω (fun i hi' => hn (mem_iUnion.mpr ⟨i,hi'⟩))
      exact hw.elim (fun h => h h1) (fun h => h h2)
    calc
      _ ≤ μ.real (⋃ i, D i) := measureReal_mono hsub
      _ ≤ ∑ i, μ.real (D i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin h, e := Finset.sum_le_sum (fun i _ => hD i)
      _ = h*e := by simp
  have H := coupledSegment μ l u (1-e) (1-e+e*M) α (h*e)
    (le_add_of_nonneg_right hp.le) hl hu hi hpart
  rwa [add_sub_cancel_left] at H

/-- Theorem 3 upper bound from the centered moment of the observed mean Y.
The premise on its centered moment is where the von Bahr–Esseen inequality
enters in the manuscript. Both noncoverage and relative length are explicit. -/
theorem precisionUpper (Y : Ω → ℝ) (p α θ r : ℝ) (hp : 0 < p) (hθ : 0 < θ)
    (hr : 0 < r) (hr' : r < 1) (hn : ∀ ω, 0 ≤ Y ω)
    (hi : Integrable Y μ) (he : (∫ ω, Y ω ∂μ) = θ)
    (hip : Integrable (fun ω => |Y ω/θ-1|^p) μ)
    (hm : (∫ ω, |Y ω/θ-1|^p ∂μ) ≤ r^p*α) :
    μ.real {ω | ¬ (Y ω/(1+r) ≤ θ ∧ θ ≤ Y ω/(1-r))} ≤ α ∧
    (∫ ω, max (Y ω/(1-r) - Y ω/(1+r)) 0 ∂μ)/θ = 2*r/(1-r^2) := by
  have hplus : 0 < 1+r := add_pos zero_lt_one hr
  have hminus : 0 < 1-r := sub_pos.mpr hr'
  constructor
  · have hmark := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun ω => Real.rpow_nonneg (abs_nonneg (Y ω/θ-1)) p))
      hip (r^p)
    have hsub : {ω | ¬ (Y ω/(1+r) ≤ θ ∧ θ ≤ Y ω/(1-r))} ⊆
        {ω | r^p ≤ |Y ω/θ-1|^p} := by
      intro ω h
      apply Real.rpow_le_rpow hr.le _ hp.le
      by_contra! hsmall
      obtain ⟨hL,hU⟩ := abs_lt.mp hsmall
      have ha := (div_lt_iff₀ hθ).mp (show Y ω / θ < 1+r by linarith)
      have hb := (lt_div_iff₀ hθ).mp (show 1-r < Y ω / θ by linarith)
      exact h ⟨(div_le_iff₀ hplus).mpr (by linarith),
        (le_div_iff₀ hminus).mpr (by linarith)⟩
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (le_of_mul_le_mul_left (hmark.trans hm) (Real.rpow_pos_of_pos hr p))
  · have hpnt (ω : Ω) : max (Y ω/(1-r) - Y ω/(1+r)) 0 = Y ω/(1-r) - Y ω/(1+r) :=
      max_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_left (hn ω) hminus (by linarith)))
    simp_rw [hpnt]
    rw [integral_sub (hi.div_const _) (hi.div_const _), integral_div, integral_div, he]
    have hdiff : 1 - r^2 = (1-r)*(1+r) := by ring
    rw [hdiff]
    field_simp
    ring

end TailBridge


