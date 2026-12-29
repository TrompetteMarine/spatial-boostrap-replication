import FieldBridge
import Joint17
/-! Theorem 2. When h = m, even full access to the field cannot remove the
lower bound. It suffices to test a common randomized rule on one-dimensional
centred laws. Each field uses independent uniform coordinates for its sign
and magnitude. The nested cutoffs e and e*t give masses 1-e, e*(1-t), e*t. -/
open MeasureTheory Set LowerBridge FieldBridge
namespace FullRate

private theorem mass (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    U.real (Ioo 0 r) = r := by
  unfold U
  rw [measureReal_restrict_apply measurableSet_Ioo, Ioo_inter_Ioo, sup_idem,
    inf_eq_left.mpr hr', Real.volume_real_Ioo_of_le hr, sub_zero]

private theorem coordinate {Z : Type} [MeasurableSpace Z] (ρ : Measure Z)
    [IsProbabilityMeasure ρ] (h : ℕ) (j : Fin h) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    ((Measure.pi (fun _ : Fin h => U.prod U)).prod ρ).real
      {ω | (ω.1 j).2 ∈ Ioo 0 e} = e := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 e
  let T := fun i : Fin h => if i = j then S else univ
  have event : {ω : (Fin h → ℝ × ℝ) × Z | (ω.1 j).2 ∈ Ioo 0 e} =
      (Set.pi univ T) ×ˢ univ := by
    ext ω
    constructor
    · intro hw
      refine ⟨?_,mem_univ _⟩
      intro i _
      by_cases h : i = j
      · subst i; simp only [T,if_true]; exact ⟨mem_univ _,hw⟩
      · simp [T,h]
    · intro hw
      have hh := hw.1 j (mem_univ j)
      simp only [T,if_true] at hh
      exact hh.2
  rw [event,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  have proj : (Measure.pi (fun _ : Fin h => U.prod U)) (Set.pi univ T) =
      (U.prod U) S := by
    rw [Measure.pi_pi]
    exact (Finset.prod_eq_single j
      (fun i _ hij => by simp [T,hij]) (by simp)).trans (by simp [T])
  rw [measureReal_def,proj]
  change (U.prod U).real (univ ×ˢ Ioo 0 e) = e
  rw [measureReal_prod_prod,measureReal_univ_eq_one,one_mul,mass e he he']

private noncomputable def mag (e M t : ℝ) : ℝ → ℝ :=
  (Ioo 0 e)ᶜ.indicator (fun _ => 1) + (Ioo 0 (e*t)).indicator (fun _ => Real.sqrt M)

private noncomputable def signed (e M t : ℝ) (x : ℝ × ℝ) : ℝ :=
  draw (1/2) 1 (-1) x.1 * mag e M t x.2

private theorem centered (e M t : ℝ) :
    Measurable (signed e M t) ∧ Integrable (signed e M t) (U.prod U) ∧
    (∫ x, signed e M t x ∂(U.prod U)) = 0 := by
  obtain ⟨hi,he⟩ := drawIntegral (1/2) 1 (-1) (by norm_num) (by norm_num)
  have hs : Measurable (draw (1/2) 1 (-1)) :=
    Measurable.piecewise measurableSet_Ioo measurable_const measurable_const
  have hm : Measurable (mag e M t) :=
    (measurable_const.indicator measurableSet_Ioo.compl).add
      (measurable_const.indicator measurableSet_Ioo)
  have hj : Integrable (mag e M t) U :=
    ((integrable_const (1:ℝ)).indicator measurableSet_Ioo.compl).add
      ((integrable_const (Real.sqrt M)).indicator measurableSet_Ioo)
  refine ⟨(hs.comp measurable_fst).mul (hm.comp measurable_snd), hi.smul_prod hj, ?_⟩
  unfold signed
  rw [integral_prod_mul,he]
  ring

private theorem moments (e M t p : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (hm : 0 ≤ M)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    Integrable (fun x => (signed e M t x ^ 2)^p) (U.prod U) ∧
    (∫ x, (signed e M t x ^ 2)^p ∂(U.prod U)) = 1-e+e*t*M^p := by
  let F : ℝ → ℝ := (Ioo 0 e)ᶜ.indicator (fun _ => 1) +
                     (Ioo 0 (e*t)).indicator (fun _ => M^p)
  have het := mul_le_of_le_one_right he ht.2
  have hsq (x : ℝ) : draw (1/2) 1 (-1) x ^ 2 = 1 := by
    unfold draw Set.piecewise
    split <;> norm_num
  have point : (fun x => (signed e M t x ^ 2)^p) = fun x : ℝ × ℝ => F x.2 := by
    funext x
    rw [signed,mul_pow,hsq,one_mul]
    by_cases h : x.2 ∈ Ioo 0 (e*t)
    · have h' : x.2 ∈ Ioo 0 e := ⟨h.1,h.2.trans_le het⟩
      simp [F,mag,h,h',Real.sq_sqrt hm]
    · by_cases h' : x.2 ∈ Ioo 0 e <;> simp [F,mag,h,h',Real.zero_rpow hp.ne']
  have i₁ := (integrable_const (μ := U) (1:ℝ)).indicator
    (measurableSet_Ioo (a := 0) (b := e)).compl
  have i₂ := (integrable_const (μ := U) (M^p)).indicator
    (measurableSet_Ioo (a := 0) (b := e*t))
  have hi : Integrable F U := i₁.add i₂
  have hs : MeasurePreserving Prod.snd (U.prod U) U := ⟨measurable_snd,by simp⟩
  rw [point]
  refine ⟨(hs.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [integral_fun_snd F, measureReal_univ_eq_one, one_smul]
  unfold F
  simp only [Pi.add_apply]
  rw [integral_add i₁ i₂, integral_indicator_const _ measurableSet_Ioo.compl,
    integral_indicator_const _ measurableSet_Ioo,measureReal_compl measurableSet_Ioo,
    measureReal_univ_eq_one,mass e he he',mass _ (mul_nonneg he ht.1) (het.trans he'),
    smul_eq_mul,smul_eq_mul,mul_one]

/-- The lower bound with all h field copies and an arbitrary audited subset.
A rule with integrable length honest on the centred one-dimensional submodel
already has a large expected relative length at an explicit admissible law.
The data use the same quadratic channels and the same aggregate at every
mixture weight. Only an actual rare draw can alter those data. -/
theorem identifying {E I Z : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (h : ℕ)
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) (b : E)
    (s : Finset (Fin h)) (rule : Z → ((Fin h → I → ℝ) × ℝ) → ℝ × ℝ)
    (p B α : ℝ) (hb : g b = 1) (hh : 0 < h) (hp : 1 < p)
    (hB : 1 < B) (ha : 0 < α) (ha' : α < 1)
    (hs : B^(p-1)*p*freq h α ≤ gap p B) :
    let P := U.prod U
    let μ := (Measure.pi (fun _ : Fin h => P)).prod ρ
    let D := fun (A : ℝ × ℝ → ℝ) (ω : (Fin h → ℝ × ℝ) × Z) =>
      rule ω.2 (Joint17.observe K g s (fun j => A (ω.1 j) • b))
    let good := fun (A : ℝ × ℝ → ℝ) (θ : ℝ) =>
      Measurable A ∧ Integrable A P ∧ (∫ x, A x ∂P) = 0 ∧
      Integrable (fun x => A x ^ 2) P ∧ (∫ x, A x ^ 2 ∂P) = θ ∧ 0 < θ ∧
      Integrable (fun x => (A x ^ 2)^p) P ∧ (∫ x, (A x ^ 2)^p ∂P) ≤ B^(p-1)*θ^p
    (∀ A θ, good A θ →
      Measurable (fun ω => (D A ω).1) ∧ Measurable (fun ω => (D A ω).2) ∧
      Integrable (fun ω => max ((D A ω).2 - (D A ω).1) 0) μ ∧
      1-α ≤ μ.real {ω | (D A ω).1 ≤ θ ∧ θ ≤ (D A ω).2}) →
    ∃ A, good A (1-freq h α) ∧ (∀ x, (g (A x • b))^2 = (A x)^2) ∧
      ((1-α)/2 * (gap p B)^(1/p)*((1-α)/2)^(1-1/p))/(h:ℝ)^(1-1/p) ≤
        (∫ ω, max ((D A ω).2 - (D A ω).1) 0 ∂μ)/(1-freq h α) := by
  intro P μ D good honest
  let e := freq h α
  let M := height p B e
  have hn : (1:ℝ) ≤ h := by exact_mod_cast hh
  have he : 0 < e := div_pos (half_pos (sub_pos.mpr ha')) (zero_lt_one.trans_le hn)
  have he' : e < 1 := (div_lt_one (zero_lt_one.trans_le hn)).mpr (by linarith)
  have hm : 0 ≤ M := (budget p B e hp hB he).1.le
  let A := signed e M
  have laws (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : good (A t) (1-e+t*(e*M)) := by
    obtain ⟨hmA,hiA,hz⟩ := centered e M t
    obtain ⟨hn₁,hn₂⟩ := LowerBridge.admissible p B e t hp hB he he' ht hs
    have hmean := moments e M t 1 he.le he'.le hm ht zero_lt_one
    simp only [Real.rpow_one] at hmean
    have hpow := moments e M t p he.le he'.le hm ht (zero_lt_one.trans hp)
    refine ⟨hmA,hiA,hz,hmean.1,?_,hn₁,hpow.1,hpow.2.le.trans hn₂⟩
    exact hmean.2.trans (by ring)
  have hbase : good (A 0) (1-e) := by
    simpa only [zero_mul,add_zero] using laws 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨hl,hu,hi,_⟩ := honest _ _ hbase
  refine ⟨A 0,hbase,fun x => by simp [hb],?_⟩
  apply lowerRate μ (fun ω => (D (A 0) ω).1) (fun ω => (D (A 0) ω).2)
    h p B α hh hp hB ha ha' hs hl hu hi
  intro _ _ t ht _ _
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  refine ⟨fun ω => (D (A t) ω).1,fun ω => (D (A t) ω).2,
          fun j => {ω | (ω.1 j).2 ∈ Ioo 0 e},(honest _ _ (laws t ht')).2.2.2,
          fun j => (coordinate ρ h j e he.le he'.le).le,?_⟩
  intro ω hnone
  have same : (fun j => A 0 (ω.1 j) • b) = (fun j => A t (ω.1 j) • b) := by
    funext j
    have hoff : (ω.1 j).2 ∉ Ioo 0 e := hnone j
    have hsmall : (ω.1 j).2 ∉ Ioo 0 (e*t) :=
      fun hh => hoff ⟨hh.1,hh.2.trans_le (mul_le_of_le_one_right he.le ht.2)⟩
    simp [A,signed,mag,hsmall,hoff]
  have hd : D (A 0) ω = D (A t) ω :=
    congrArg (rule ω.2) (congrArg (Joint17.observe K g s) same)
  exact ⟨congrArg Prod.fst hd,congrArg Prod.snd hd⟩

end FullRate
