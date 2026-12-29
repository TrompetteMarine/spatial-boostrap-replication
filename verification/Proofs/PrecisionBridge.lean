import MeanBridge
import TailBridge
/-! Raw observations in I013 §§6.1–6.2. The radii depend only on the known
relative moment bound, the confidence level and the observation count.
Here W is the squared normalized total, p = ν and θ > 0. -/
open MeasureTheory ProbabilityTheory Finset
namespace PrecisionBridge
noncomputable section

noncomputable def radius (h : ℕ) (p B α : ℝ) : ℝ :=
  (2*(1+B^(p-1))/α)^(1/p)/(h:ℝ)^(1-1/p)

noncomputable def avg {Ω : Type} {h : ℕ} (W : Fin h → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, W i ω)/(h:ℝ)

/-- The chosen radius exhibits the rate h^{-(1-1/p)} directly. -/
theorem radiusIdentity (h : ℕ) (p B α : ℝ) (hh : 0 < h)
    (hp : 1 < p) (hB : 1 < B) (ha : 0 < α) :
    0 < radius h p B α ∧
    2*(1+B^(p-1))/(h:ℝ)^(p-1) = (radius h p B α)^p*α := by
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hp0 := zero_lt_one.trans hp
  have hB0 := zero_lt_one.trans hB
  have hx : 0 < 2*(1+B^(p-1))/α := by positivity
  have he : (1-1/p)*p = p-1 := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hp0.ne']
  unfold radius
  refine ⟨by positivity, ?_⟩
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hh'.le, he,
    ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hp0.ne', Real.rpow_one]
  field_simp
  ring

/-- The expected relative length is bounded by an explicit multiple
of the radius throughout the range r ≤ 1/2. -/
theorem rateBound (h : ℕ) (p B α : ℝ) (hh : 0 < h)
    (hp : 1 < p) (hB : 1 < B) (ha : 0 < α) (hr : radius h p B α ≤ 1/2) :
    2*radius h p B α/(1-(radius h p B α)^2) ≤
      (8/3)*(2*(1+B^(p-1))/α)^(1/p)/(h:ℝ)^(1-1/p) := by
  have h0 := (radiusIdentity h p B α hh hp hB ha).1
  have hq : (radius h p B α)^2 ≤ 1/4 := by nlinarith
  rw [mul_div_assoc (8/3:ℝ)]
  change _ ≤ (8/3)*radius h p B α
  apply (div_le_iff₀ (by linarith : 0 < 1-(radius h p B α)^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hq h0.le]

private theorem scaled {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {h : ℕ} (W : Fin h → Ω → ℝ) (p B θ c a M : ℝ)
    (hc : 0 < c) (hc1 : θ/c = a) (hc2 : B^(p-1)*θ^p / c^p = M)
    (hm : ∀ i, Measurable (W i)) (hind : iIndepFun W μ)
    (hn : ∀ i ω, 0 ≤ W i ω) (hi : ∀ i, Integrable (W i) μ)
    (he : ∀ i, (∫ ω, W i ω ∂μ) = θ)
    (hv : ∀ i, Integrable (fun ω => W i ω ^ p) μ)
    (hb : ∀ i, (∫ ω, W i ω ^ p ∂μ) ≤ B^(p-1)*θ^p) :
    let Z := fun i ω => W i ω / c
    (∀ i, Measurable (Z i)) ∧ iIndepFun Z μ ∧ (∀ i ω, 0 ≤ Z i ω) ∧
    (∀ i, Integrable (Z i) μ) ∧ (∀ i, (∫ ω, Z i ω ∂μ) = a) ∧
    (∀ i, Integrable (fun ω => Z i ω ^ p) μ) ∧
    (∀ i, (∫ ω, Z i ω ^ p ∂μ) ≤ M) := by
  refine ⟨fun i => (hm i).div_const c, hind.comp (fun _ x => x/c)
    (fun _ => measurable_id'.div_const c), fun i ω => div_nonneg (hn i ω) hc.le,
    fun i => (hi i).div_const c, ?_, ?_, ?_⟩
  · intro i
    rw [integral_div, he, hc1]
  · intro i
    simp_rw [Real.div_rpow (hn i _) hc.le]
    exact (hv i).div_const _
  · intro i
    simp_rw [Real.div_rpow (hn i _) hc.le]
    rw [integral_div, ← hc2]
    exact div_le_div_of_nonneg_right (hb i) (Real.rpow_nonneg hc.le _)

/-- Theorem 3, positive-mean upper half, from independent raw squared totals.
No concentration or centered-moment bound for their mean is assumed. -/
theorem precision {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : ℕ} (W : Fin h → Ω → ℝ) (p B θ α : ℝ)
    (hh : 0 < h) (hp : 1 < p) (hp2 : p ≤ 2) (hB : 1 < B) (ht : 0 < θ)
    (ha : 0 < α) (hr : radius h p B α < 1)
    (hm : ∀ i, Measurable (W i)) (hind : iIndepFun W μ)
    (hn : ∀ i ω, 0 ≤ W i ω) (hi : ∀ i, Integrable (W i) μ)
    (he : ∀ i, (∫ ω, W i ω ∂μ) = θ)
    (hv : ∀ i, Integrable (fun ω => W i ω ^ p) μ)
    (hb : ∀ i, (∫ ω, W i ω ^ p ∂μ) ≤ B^(p-1)*θ^p) :
    let r := radius h p B α
    μ.real {ω | ¬ (avg W ω/(1+r) ≤ θ ∧ θ ≤ avg W ω/(1-r))} ≤ α ∧
    (∫ ω, max (avg W ω/(1-r) - avg W ω/(1+r)) 0 ∂μ)/θ = 2*r/(1-r^2) := by
  obtain ⟨hz, hzI, hz0, hzi, hze, hzv, hzb⟩ :=
    scaled μ W p B θ θ 1 (B^(p-1)) ht (div_self ht.ne')
      (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht p).ne') hm hind hn hi he hv hb
  obtain ⟨hiN, hbN⟩ := MeanBridge.normalized μ univ (fun i ω => W i ω/θ) p
    (B^(p-1)) hp hp2 (by simpa using hh) hz hzI hz0 hzi hze hzv hzb
  have heq (ω : Ω) : (∑ i, W i ω/θ)/(h:ℝ) = avg W ω / θ := by
    unfold avg
    rw [← Finset.sum_div]
    ring
  simp only [card_univ, Fintype.card_fin, heq] at hiN hbN
  obtain ⟨hr0, heR⟩ := radiusIdentity h p B α hh hp hB ha
  have hiY : Integrable (avg W) μ := (integrable_finset_sum univ (fun i _ => hi i)).div_const _
  have hnY : ∀ ω, 0 ≤ avg W ω := fun ω => div_nonneg
    (Finset.sum_nonneg fun i _ => hn i ω) (Nat.cast_nonneg _)
  have heY : (∫ ω, avg W ω ∂μ) = θ := by
    unfold avg
    rw [integral_div, integral_finset_sum _ (fun i _ => hi i)]
    simp [he, hh.ne']
  exact TailBridge.precisionUpper μ (avg W) p α θ _ (zero_lt_one.trans hp)
    ht hr0 hr hnY hiY heY hiN (hbN.trans heR.le)

/-- Theorem 2 for a raw, observable and integrable S that bounds the latent sum.
The strictly feasible endpoint and randomized endpoint contain no unknown θ. -/
theorem observableUpper {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {j : ℕ} (W : Fin j → Ω → ℝ) (S : Ω → ℝ) (p B θ : ℝ)
    (hp : 1 < p) (hB : 1 < B) (ht : 0 < θ)
    (hm : ∀ i, Measurable (W i)) (hind : iIndepFun W μ)
    (hn : ∀ i ω, 0 ≤ W i ω) (hi : ∀ i, Integrable (W i) μ)
    (he : ∀ i, (∫ ω, W i ω ∂μ) = θ)
    (hv : ∀ i, Integrable (fun ω => W i ω ^ p) μ)
    (hb : ∀ i, (∫ ω, W i ω ^ p ∂μ) ≤ B^(p-1)*θ^p)
    (hSm : Measurable S) (hSi : Integrable S μ) (hS : ∀ ω, (∑ i, W i ω) ≤ S ω) :
    let d := p/(p-1)
    let q := 1-1/B
    (∀ α : ℝ, 0 < α → q^j < α →
      Integrable (fun ω => d*S ω/(B*(1-q^j/α))) μ ∧
      μ.real {ω | d*S ω/(B*(1-q^j/α)) < θ} ≤ α) ∧
    (μ.prod (volume.restrict (Set.Ioo (0:ℝ) 1))).real
      {z | d*S z.1/(B*z.2) < θ} ≤ q^j := by
  have hb0 := zero_lt_one.trans hB
  have hd : 0 < p/(p-1) := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have hc := mul_pos hb0 ht
  have hdiv : B^(p-1)*θ^p/(B*θ)^p = 1/B := by
    rw [Real.mul_rpow hb0.le ht.le, Real.rpow_sub_one hb0.ne']
    have bp := Real.rpow_pos_of_pos hb0 p
    have tp := Real.rpow_pos_of_pos ht p
    field_simp
    ring
  obtain ⟨hz, hzI, hz0, hzi, hze, hzv, hzb⟩ :=
    scaled μ W p B θ (B*θ) (1/B) (1/B) hc (by field_simp; ring) hdiv hm hind hn hi he hv hb
  let A (ω : Ω) := (p/(p-1))*(S ω/(B*θ))
  have hA (ω : Ω) : p/(p-1)*(∑ i, W i ω/(B*θ)) ≤ A ω := by
    rw [← Finset.sum_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hS ω) hc.le) hd.le
  have hAm : Measurable A := (hSm.div_const _).const_mul _
  have hAi : Integrable A μ := (hSi.div_const _).const_mul _
  have heq (ω : Ω) (r : ℝ) : θ*A ω/r = p/(p-1)*S ω/(B*r) := by
    have ht' : θ*A ω = p/(p-1)*S ω/B := by
      unfold A
      rw [mul_left_comm θ, ← mul_div_assoc, mul_comm B θ, mul_div_mul_left _ _ ht.ne', ← mul_div_assoc]
    rw [ht', div_div]
  constructor
  · intro α ha hs
    have hc' := TailBridge.strictUpper μ (fun i ω => W i ω/(B*θ)) A p (1/B)
      α θ hp ha hs ht hzI hz hz0 hzi hzv hze hzb hA hAi
    simpa only [heq] using hc'
  · have hc' := TailBridge.randomizedUpper μ (fun i ω => W i ω/(B*θ)) A p (1/B)
      θ hp ht hzI hz hz0 hzi hzv hze hzb hA hAm
    simpa only [heq] using hc'

end
end PrecisionBridge
