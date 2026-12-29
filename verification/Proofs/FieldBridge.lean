import TailBridge
/-! An explicit signed field experiment for the necessary half of I013 Theorem 2.
Write m=1/B and p=ν. Directions v have normalized total one. A finite audit
and all quadratic readings are retained. The observed part has j draws, and
an extra n draws only appear when v is invisible to every quadratic reading. -/
open MeasureTheory Set TailBridge
namespace FieldBridge
noncomputable section

noncomputable def U : Measure ℝ := volume.restrict (Ioo 0 1)

instance uniformProbability : IsProbabilityMeasure U := by
  constructor
  simp [U, Real.volume_Ioo]

/-- A two-atom random variable on a uniform draw. -/
noncomputable def draw (r a b : ℝ) : ℝ → ℝ :=
  (Ioo 0 r).piecewise (fun _ => a) (fun _ => b)

theorem drawIntegral (r a b : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Integrable (draw r a b) U ∧ (∫ x, draw r a b x ∂U) = r*a+(1-r)*b := by
  have ha : IntegrableOn (fun _ : ℝ => a) (Ioo 0 r) U := (integrable_const a).integrableOn
  have hb : IntegrableOn (fun _ : ℝ => b) (Ioo 0 r)ᶜ U := (integrable_const b).integrableOn
  have h : U.real (Ioo 0 r) = r := by
    unfold U
    rw [measureReal_restrict_apply measurableSet_Ioo, Ioo_inter_Ioo, sup_idem,
      inf_eq_left.mpr hr'.le, Real.volume_real_Ioo_of_le hr.le, sub_zero]
  unfold draw
  refine ⟨Integrable.piecewise measurableSet_Ioo ha hb, ?_⟩
  rw [integral_piecewise measurableSet_Ioo ha hb, setIntegral_const, setIntegral_const,
    measureReal_compl measurableSet_Ioo, h, measureReal_univ_eq_one, smul_eq_mul, smul_eq_mul]

noncomputable def W (m t : ℝ) := draw ((1-m)/(1-m/t)) 1 (t/m)

theorem drawMoments (m t p : ℝ) (hm : 0 < m) (hm' : m < 1) (ht : 1 < t) (hp : 1 < p) :
    Integrable (W m t) U ∧ (∫ x, W m t x ∂U) = t ∧
    Integrable (fun x => W m t x ^ p) U ∧
    (∫ x, W m t x ^ p ∂U) ≤ (1/m)^(p-1)*t^p := by
  let r := (1-m)/(1-m/t)
  obtain ⟨hr, hr', _, h1, h2⟩ := HtBoundary.twoPoint m t p hm hm' ht hp
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hbig := div_pos ht0 hm
  obtain ⟨hi,he⟩ := drawIntegral r 1 (t/m) hr hr'
  have heq : r*1+(1-r)*(t/m) = t := by
    have hu : r*(m/t)+(1-r)*1 = m := h1
    calc
      _ = (r*(m/t)+(1-r)*1)*(t/m) := by field_simp
      _ = t := by rw [hu]; field_simp
  have hi' := drawIntegral r 1 ((t/m)^p) hr hr'
  have hid : (fun x => W m t x ^ p) = draw r 1 ((t/m)^p) := by
    ext x
    by_cases h : x ∈ Ioo 0 r
    · simp [W, draw, r, Set.piecewise, show x ∈ Ioo 0 ((1-m)/(1-m/t)) from h]
    · simp [W, draw, r, Set.piecewise, show x ∉ Ioo 0 ((1-m)/(1-m/t)) from h]
  refine ⟨hi, he.trans heq, ?_, ?_⟩
  · rw [hid]
    exact hi'.1
  rw [hid, hi'.2]
  have hb := mul_le_mul_of_nonneg_right
    (show r*(m/t)^p+(1-r)*1 ≤ m from h2) (Real.rpow_nonneg hbig.le p)
  calc
    _ = (r*(m/t)^p+(1-r)*1)*(t/m)^p := by
      rw [add_mul, mul_assoc, ← Real.mul_rpow (div_pos hm ht0).le hbig.le,
        show (m/t)*(t/m) = 1 by field_simp, Real.one_rpow, mul_one]
      ring
    _ ≤ m*(t/m)^p := hb
    _ = _ := by
      rw [Real.rpow_sub_one (one_div_pos.mpr hm).ne', show t/m = (1/m)*t by ring,
        Real.mul_rpow (one_div_pos.mpr hm).le ht0.le]
      field_simp
      ring

noncomputable def amp (m t : ℝ) (x : ℝ × ℝ) : ℝ :=
  draw (1/2) 1 (-1) x.1 * Real.sqrt (W m t x.2)

theorem squareAmp (m t : ℝ) (hm : 0 < m) (ht : 0 < t) (x : ℝ × ℝ) :
    amp m t x ^ 2 = W m t x.2 := by
  have hsign : draw (1/2) 1 (-1) x.1 ^ 2 = 1 := by
    unfold draw Set.piecewise
    split <;> norm_num
  have hn : 0 ≤ W m t x.2 := by
    unfold W draw Set.piecewise
    split
    · exact zero_le_one
    · exact (div_pos ht hm).le
  unfold amp
  rw [mul_pow, hsign, one_mul, Real.sq_sqrt hn]

theorem signedCentered (m t : ℝ) (hm : 0 < m) (hm' : m < 1) (ht : 1 < t) :
    Integrable (amp m t) (U.prod U) ∧ (∫ x, amp m t x ∂(U.prod U)) = 0 := by
  obtain ⟨hr, hr', _⟩ := HtBoundary.twoPoint m t 2 hm hm' ht one_lt_two
  obtain ⟨hi, he⟩ := drawIntegral (1/2) 1 (-1) (by norm_num) (by norm_num)
  have hj : Integrable (fun x => Real.sqrt (W m t x)) U := by
    have heq : (fun x => Real.sqrt (W m t x)) =
        draw ((1-m)/(1-m/t)) 1 (Real.sqrt (t/m)) := by
      ext x
      simp only [W, draw, Set.piecewise]
      split <;> simp
    rw [heq]
    exact (drawIntegral _ _ _ hr hr').1
  refine ⟨hi.smul_prod hj, ?_⟩
  rw [show (∫ x, amp m t x ∂(U.prod U)) =
        (∫ x, draw (1/2) 1 (-1) x ∂U)*(∫ x, Real.sqrt (W m t x) ∂U) from
        integral_prod_mul (draw (1/2) 1 (-1)) (fun x => Real.sqrt (W m t x)), he]
  ring

/-- Admissibility of the signed amplitude on its actual product probability
space. This realizes the normalized total on any direction with g(v)=1. -/
theorem admissible (m t p : ℝ) (hm : 0 < m) (hm' : m < 1) (ht : 1 < t) (hp : 1 < p) :
    Integrable (amp m t) (U.prod U) ∧ (∫ x, amp m t x ∂(U.prod U)) = 0 ∧
    Integrable (fun x => amp m t x ^ 2) (U.prod U) ∧
    (∫ x, amp m t x ^ 2 ∂(U.prod U)) = t ∧
    Integrable (fun x => (amp m t x ^ 2)^p) (U.prod U) ∧
    (∫ x, (amp m t x ^ 2)^p ∂(U.prod U)) ≤ (1/m)^(p-1)*t^p := by
  obtain ⟨hi,he⟩ := signedCentered m t hm hm' ht
  obtain ⟨hi',he',hip,hep⟩ := drawMoments m t p hm hm' ht hp
  have hs : MeasurePreserving Prod.snd (U.prod U) U := ⟨measurable_snd, by simp⟩
  refine ⟨hi,he,?_⟩
  simp_rw [squareAmp m t hm (zero_lt_one.trans ht)]
  refine ⟨(hs.integrable_comp hi'.aestronglyMeasurable).mpr hi', ?_,
    (hs.integrable_comp hip.aestronglyMeasurable).mpr hip, ?_⟩
  · rw [integral_fun_snd (W m t), measureReal_univ_eq_one, one_smul, he']
  · rw [integral_fun_snd (fun y => W m t y ^ p), measureReal_univ_eq_one, one_smul]
    exact hep

abbrev Release (β : Type) (j n : ℕ) :=
  ℝ × (Fin j → β → ℝ) × (Fin n → β → ℝ)

noncomputable def release {E β : Type} [AddCommGroup E] [Module ℝ E] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (A : Finset (Fin j))
    (X : Fin j → E) (Y : Fin n → E) : Release β j n :=
  (∑ i ∈ A, (g (X i))^2, (fun i b => Q b (X i)), fun i b => Q b (Y i))

noncomputable def baseline {E β : Type} {j n : ℕ} (Q : β → E → ℝ) (v : E)
    (A : Finset (Fin j)) : Release β j n :=
  ((A.card : ℝ), (fun _ b => Q b v), (fun _ b => Q b v))

noncomputable def panel {E : Type} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (v : E) (m t : ℝ) (s x : Fin j → ℝ) (i : Fin j) : E :=
  amp m t (s i,x i) • v

/-- The statistics computed on the vector field agree exactly with the
one-dimensional two-atom experiment, even off the all-low event. -/
theorem rayReadings {E β : Type} [AddCommGroup E] [Module ℝ E]
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (hg : g v = 1)
    (hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (m t : ℝ) (hm : 0 < m) (ht : 0 < t) (x : ℝ × ℝ) :
    g (amp m t x • v) = amp m t x ∧
    (g (amp m t x • v))^2 = W m t x.2 ∧
    ∀ b, Q b (amp m t x • v) = W m t x.2 * Q b v := by
  have he : g (amp m t x • v) = amp m t x := by simp [hg]
  refine ⟨he, by rw [he, squareAmp m t hm ht], ?_⟩
  intro b
  rw [hQ, squareAmp m t hm ht]

/-- At the comparison population every field is ±v, independently signed.
Its released data are deterministic irrespective of the realized signs. -/
theorem constantRelease {E β : Type} [AddCommGroup E] [Module ℝ E] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (hg : g v = 1) (hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (s : Fin j → ℝ) (s' : Fin n → ℝ)
    (hs : ∀ i, (s i)^2 = 1) (hs' : ∀ i, (s' i)^2 = 1) :
    release g Q A (fun i => s i • v) (fun i => s' i • v) = baseline Q v A := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (∑ i ∈ A, (g (s i • v))^2) = A.card
    simp [hg, hs]
  · funext i b
    change Q b (s i • v) = Q b v
    rw [hQ, hs, one_mul]
  · funext i b
    change Q b (s' i • v) = Q b v
    rw [hQ, hs', one_mul]

/-- All-low event forces identical released data for every sign, all draws
of the additional fields, and every prespecified audit subset A. When
n=0 this permits arbitrary quadratic channels. Otherwise Q_b(v)=0. -/
theorem sameRelease {E β : Type} [AddCommGroup E] [Module ℝ E] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (hg : g v = 1) (hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (hnull : n = 0 ∨ ∀ b, Q b v = 0)
    (m t : ℝ) (hm : 0 < m) (ht : 1 < t)
    (s x : Fin j → ℝ) (s' y : Fin n → ℝ)
    (hL : x ∈ Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t)))) :
    release g Q A (panel v m t s x) (panel v m t s' y) = baseline Q v A := by
  have ha (i : Fin j) : amp m t (s i,x i) ^ 2 = 1 := by
    rw [squareAmp m t hm (zero_lt_one.trans ht)]
    change W m t (x i) = 1
    have hi : x i ∈ Ioo 0 ((1-m)/(1-m/t)) := hL i (mem_univ i)
    simp [W, draw, Set.piecewise, hi]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (∑ i ∈ A, (g (amp m t (s i,x i) • v))^2) = A.card
    simp [map_smul, hg, ha]
  · funext i b
    change Q b (amp m t (s i,x i) • v) = Q b v
    rw [hQ, ha, one_mul]
  · funext i b
    change Q b (amp m t (s' i,y i) • v) = Q b v
    rcases hnull with hz|hz
    · exact False.elim (by have hi := i.isLt; omega)
    · rw [hQ, hz, mul_zero]

abbrev Aux (j n : ℕ) (Ω : Type) :=
  (Fin n → ℝ) × (Fin j → ℝ) × (Fin n → ℝ) × Ω

abbrev auxiliary {Ω : Type} [MeasurableSpace Ω] (j n : ℕ) (ρ : Measure Ω) :
    Measure (Aux j n Ω) := (trials n).prod ((trials j).prod ((trials n).prod ρ))

noncomputable def data {E β Ω : Type} [AddCommGroup E] [Module ℝ E] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j)) (m t : ℝ)
    (z : (Fin j → ℝ) × Aux j n Ω) : Release β j n :=
  release g Q A (panel v m t z.2.2.1 z.1) (panel v m t z.2.2.2.1 z.2.1)

/-- The necessary half of Theorem 2 for the finite signed family, including
an independent random seed. The assumption is ordinary noncoverage ≤ α
on the displayed admissible alternatives, not conditional sample agreement.
Take j=m_T, n=0 for unrestricted windows. For a common null direction take
j=k, n=m_T-k, and A=univ. Empty β gives the audit-only experiment. -/
theorem fieldNecessity {E β Ω : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (hg : g v = 1) (hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (hnull : n = 0 ∨ ∀ b, Q b v = 0)
    (m p α : ℝ) (hm : 0 < m) (hm' : m < 1) (hp : 1 < p)
    (hj : 0 < j) (ha : α ≤ (1-m)^j)
    (L R : Release β j n → Ω → ℝ)
    (hl : Measurable (L (baseline Q v A))) (hu : Measurable (R (baseline Q v A)))
    (honest : ∀ t : ℝ, 1 < t →
      Integrable (amp m t) (U.prod U) → (∫ x, amp m t x ∂(U.prod U)) = 0 →
      Integrable (fun x => amp m t x ^ 2) (U.prod U) →
      (∫ x, amp m t x ^ 2 ∂(U.prod U)) = t →
      Integrable (fun x => (amp m t x ^ 2)^p) (U.prod U) →
      (∫ x, (amp m t x ^ 2)^p ∂(U.prod U)) ≤ (1/m)^(p-1)*t^p →
      ((trials j).prod (auxiliary j n ρ)).real
        {z | ¬ (L (data g Q v A m t z) z.2.2.2.2 ≤ t ∧
                    t ≤ R (data g Q v A m t z) z.2.2.2.2)} ≤ α) :
    ¬ Integrable (fun ω => max (R (baseline Q v A) ω - L (baseline Q v A) ω) 0) ρ := by
  let base : Release β j n := baseline Q v A
  let seed : Aux j n Ω → Ω := fun z => z.2.2.2
  have hs : MeasurePreserving seed (auxiliary j n ρ) ρ := by
    have h1 : MeasurePreserving Prod.snd (auxiliary j n ρ)
        ((trials j).prod ((trials n).prod ρ)) :=
      ⟨measurable_snd, by simp [auxiliary]⟩
    have h2 : MeasurePreserving Prod.snd ((trials j).prod ((trials n).prod ρ))
        ((trials n).prod ρ) := ⟨measurable_snd, by simp⟩
    have h3 : MeasurePreserving Prod.snd ((trials n).prod ρ) ρ := ⟨measurable_snd, by simp⟩
    exact h3.comp (h2.comp h1)
  intro hlen
  have hin := (hs.integrable_comp hlen.aestronglyMeasurable).mpr hlen
  refine TailBridge.impossible (auxiliary j n ρ) (L base ∘ seed) (R base ∘ seed)
    j m α hm hm' hj ha (hl.comp hs.measurable) (hu.comp hs.measurable) ?_ hin
  intro t ht
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := admissible m t p hm hm' ht hp
  refine ⟨(fun z => L (data g Q v A m t z) z.2.2.2.2),
    (fun z => R (data g Q v A m t z) z.2.2.2.2),
    honest t ht h1 h2 h3 h4 h5 h6, ?_⟩
  intro x hx z
  have hd : data g Q v A m t (x,z) = base :=
    sameRelease g Q v A hg hQ hnull m t hm ht z.2.1 x z.2.2.1 z.1 hx
  dsimp only [Function.comp_apply]
  rw [hd]
  exact ⟨rfl,rfl⟩

end
end FieldBridge
