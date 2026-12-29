import StressBridge
import Mathlib.Data.EReal.Basic

/-! Audit bounds with j allowed to be zero. In sections 1–3 below, m = 1/B,
p = ν. The experiment, the admissibility result for the signed ray, and the
length integrals are the retained modules' definitions and theorems. -/
open MeasureTheory Set TailBridge FieldBridge Filter Topology
namespace Audit17

/-- A single lower bound for all j. At j=0 the coverage constraint directly
gives δ ≥ 1−α. When j>0 an existing sharper bound gives δ ≥ m/t. -/
theorem inclusion (j : ℕ) (m t α δ : ℝ) (hm : 0 < m) (hm' : m < 1)
    (ht : 1 < t) (ha0 : 0 ≤ α) (ha1 : α < 1) (ha : α ≤ (1-m)^j)
    (h : ((1-m)/(1-m/t))^j * (1-δ) ≤ α) : ((1-α)*m)/t ≤ δ := by
  rw [mul_div_assoc]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [hj, pow_zero, one_mul] at h
    have hu : m/t ≤ 1 := ((div_lt_self hm ht).trans hm').le
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ha1.le) hu).trans (by linarith)
  · have hh := HtBoundary.length m t δ j hm hm' ht hj (h.trans ha)
    exact (mul_le_of_le_one_left (div_nonneg hm.le (zero_lt_one.trans ht).le)
      (sub_le_self 1 ha0)).trans hh

/-- Use the complete event that all j observations have the low value.
At j=0 the experiment has no such coordinates and this event is universal. -/
private theorem transfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (j : ℕ) (m t α : ℝ)
    (hm : 0 < m) (hm' : m < 1) (ht : 1 < t) (ha0 : 0 ≤ α) (ha1 : α < 1)
    (ha : α ≤ (1-m)^j) (hl : Measurable l) (hu : Measurable u)
    (l' u' : (Fin j → ℝ) × Ω → ℝ)
    (hc : ((trials j).prod μ).real {z | ¬ (l' z ≤ t ∧ t ≤ u' z)} ≤ α)
    (hagree : ∀ v ∈ Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t))), ∀ ω,
        l' (v,ω) = l ω ∧ u' (v,ω) = u ω) :
    ((1-α)*m)/t ≤ μ.real {ω | l ω ≤ t ∧ t ≤ u ω} := by
  obtain ⟨hr, hr', _⟩ := HtBoundary.twoPoint m t 2 hm hm' ht one_lt_two
  let D := Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t)))
  let C := {ω | l ω ≤ t ∧ t ≤ u ω}
  have hC : MeasurableSet C :=
    (measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const hu)
  have hsub : D ×ˢ Cᶜ ⊆ {z | ¬ (l' z ≤ t ∧ t ≤ u' z)} := by
    rintro ⟨v,ω⟩ ⟨hv,hw⟩
    obtain ⟨h1,h2⟩ := hagree v hv ω
    change ¬ (l' (v,ω) ≤ t ∧ t ≤ u' (v,ω))
    rw [h1,h2]
    exact hw
  have hb := (measureReal_mono hsub (measure_ne_top ((trials j).prod μ) _)).trans hc
  have hD : (trials j).real D = ((1-m)/(1-m/t))^j := allLow j _ hr hr'
  rw [measureReal_prod_prod, hD, measureReal_compl hC, measureReal_univ_eq_one] at hb
  exact inclusion j m t α (μ.real C) hm hm' ht ha0 ha1 ha hb

/-- Necessity on the explicit signed family, with all windows, one aggregate
audit and an independent random seed. In the zero-audit invisible case set
j=0 and n to the full number of fields. -/
theorem fieldNecessity {E β Ω : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (hg : g v = 1) (hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (hnull : n = 0 ∨ ∀ b, Q b v = 0)
    (m p α : ℝ) (hm : 0 < m) (hm' : m < 1) (hp : 1 < p)
    (ha0 : 0 ≤ α) (ha1 : α < 1) (ha : α ≤ (1-m)^j)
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
  refine HtLength.infinite (auxiliary j n ρ) (L base ∘ seed) (R base ∘ seed)
    ((1-α)*m) (mul_pos (sub_pos.mpr ha1) hm)
    (hl.comp hs.measurable) (hu.comp hs.measurable) ?_ hin
  intro t ht
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := admissible m t p hm hm' ht hp
  refine transfer (auxiliary j n ρ) (L base ∘ seed) (R base ∘ seed) j m t α
    hm hm' ht ha0 ha1 ha (hl.comp hs.measurable) (hu.comp hs.measurable)
    (fun z => L (data g Q v A m t z) z.2.2.2.2)
    (fun z => R (data g Q v A m t z) z.2.2.2.2)
    (honest t ht h1 h2 h3 h4 h5 h6) ?_
  intro x hx z
  have hd : data g Q v A m t (x,z) = base :=
    sameRelease g Q v A hg hQ hnull m t hm ht z.2.1 x z.2.2.1 z.1 hx
  dsimp only [Function.comp_apply]
  rw [hd]
  exact ⟨rfl,rfl⟩

/-- At fixed common readings the rule depends on the sum of j audited W's
and on a seed. For j=0 the sum vanishes. The bound still grows with T. -/
theorem logarithmic {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (j : ℕ) (m α p T : ℝ) (hp : 1 < p) (hT : 1 ≤ T)
    (L R : ℝ → Ω → ℝ)
    (hm : 0 < m) (hm' : m < 1) (ha0 : 0 ≤ α) (ha1 : α < 1) (ha : α ≤ (1-m)^j)
    (hl : Measurable (L j)) (hu : Measurable (R j))
    (honest : ∀ t : ℝ, 1 < t → t ≤ T →
      (∫ x, W m t x ∂U) = t →
      (∫ x, W m t x ^ p ∂U) ≤ (1/m)^(p-1)*t^p →
      ((trials j).prod μ).real
        {z | ¬ (L (∑ i, W m t (z.1 i)) z.2 ≤ t ∧
               t ≤ R (∑ i, W m t (z.1 i)) z.2)} ≤ α)
    (hi : Integrable (fun ω => max (R j ω - L j ω) 0) μ) :
    (1-α)*m*Real.log T ≤ ∫ ω, max (R j ω - L j ω) 0 ∂μ := by
  refine StressBridge.bounded μ (L j) (R j) ((1-α)*m) T hT hl hu ?_ hi
  intro t ht htt
  obtain ⟨_,h1,_,h2⟩ := drawMoments m t p hm hm' ht hp
  refine transfer μ (L j) (R j) j m t α hm hm' ht ha0 ha1 ha hl hu
    (fun z => L (∑ i, W m t (z.1 i)) z.2)
    (fun z => R (∑ i, W m t (z.1 i)) z.2)
    (honest t ht htt h1 h2) ?_
  intro v hv ω
  have hh (i : Fin j) : W m t (v i) = 1 := by
    have hi' : v i ∈ Ioo 0 ((1-m)/(1-m/t)) := hv i (mem_univ i)
    simp [W, draw, Set.piecewise, hi']
  have hvv : (∑ i, W m t (v i)) = (j:ℝ) := by simp [hh]
  dsimp only
  rw [hvv]
  exact ⟨rfl,rfl⟩

/-- Finite covariance without a quantitative tail bound. From the no-shock
inequality at all contaminated means, recover the actual probability mass
required at positive infinity. The endpoint may be extended-real. -/
theorem infiniteMass {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Ω → EReal) (θ α : ℝ) (k : ℕ)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∀ t : ℝ, θ < t →
      r^k * μ.real {ω | V ω < (t : EReal)} ≤ α) :
    1-α ≤ μ.real {ω | V ω = ⊤} := by
  let b : ℕ → ℝ := fun n => θ + (n:ℝ) + 1
  let A : ℕ → Set Ω := fun n => {ω | V ω < (b n : EReal)}
  have hm : Monotone A := by
    intro i j hij ω hw
    change V ω < (b i : EReal) at hw
    exact hw.trans_le (EReal.coe_le_coe_iff.mpr
      (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr hij)) le_rfl))
  have bound (n : ℕ) : μ.real (A n) ≤ α := by
    have hb : θ < b n := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht : Tendsto (fun r : ℝ => r^k) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ)^k)) :=
      (continuous_pow k).continuousWithinAt
    have hf : ∀ᶠ r in 𝓝[<] (1 : ℝ), r^k * μ.real (A n) ≤ α := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      exact h r hr.1 hr.2 (b n) hb
    simpa only [one_pow, one_mul] using le_of_tendsto (ht.mul_const (μ.real (A n))) hf
  have hpos : 0 ≤ α := measureReal_nonneg.trans (bound 0)
  have htotal : μ.real (⋃ n, A n) ≤ α := by
    rw [measureReal_def]
    apply ENNReal.toReal_le_of_le_ofReal hpos
    rw [hm.measure_iUnion]
    exact iSup_le fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ (A n)) hpos).mpr (bound n)
  have cases' (x : EReal) : (∃ n : ℕ, x < (b n : EReal)) ∨ x = ⊤ := by
    cases x using EReal.rec with
    | bot => exact Or.inl ⟨0, EReal.bot_lt_coe _⟩
    | coe x =>
      obtain ⟨n, hn⟩ := exists_nat_gt (x - θ)
      refine Or.inl ⟨n, EReal.coe_lt_coe_iff.mpr ?_⟩
      unfold b
      linarith
    | top => exact Or.inr rfl
  have hall : (⋃ n, A n) ∪ {ω | V ω = ⊤} = univ := by
    apply eq_univ_of_forall
    intro ω
    rcases cases' (V ω) with ⟨n,hn⟩ | he
    · exact Or.inl (mem_iUnion.mpr ⟨n,hn⟩)
    · exact Or.inr he
  have hs := measureReal_union_le (μ := μ) (⋃ n, A n) {ω | V ω = ⊤}
  rw [hall, measureReal_univ_eq_one] at hs
  linarith

end Audit17
