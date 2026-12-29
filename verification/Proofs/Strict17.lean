import TailBridge
open MeasureTheory Set TailBridge
namespace Strict17
/-- Uniformly admissible two-atom squared totals for the strict regime. -/
theorem support (B M p ν : ℝ) (hb : 1 < B) (hm : 1 < M) (hp : 1/B ≤ p)
    (hp1 : p ≤ 1) (hv : 1 < ν) :
    let t := 1+p*(M-1)
    M ≤ B*t ∧ (1-p)+p*M^ν ≤ B^(ν-1)*t^ν := by
  intro t
  have hb0 := zero_lt_one.trans hb
  have hm0 := zero_lt_one.trans hm
  have hp0 := (one_div_pos.mpr hb0).trans_le hp
  have ht : 0 < t := by unfold t; have := sub_pos.mpr hm; positivity
  have hd : M ≤ B*t := by
    dsimp [t]
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb0).mp hp) (sub_nonneg.mpr hm.le)
    nlinarith
  have hx : 1 ≤ M^(ν-1) := Real.one_le_rpow hm.le (sub_nonneg.mpr hv.le)
  refine ⟨hd, ?_⟩
  calc
    _ ≤ (1-p)*M^(ν-1) + p*M^ν :=
      add_le_add (le_mul_of_one_le_right (sub_nonneg.mpr hp1) hx) le_rfl
    _ = M^(ν-1) * t := by
      have hh := Real.rpow_add_one hm0.ne' (ν-1)
      rw [sub_add_cancel] at hh
      unfold t
      rw [hh]
      ring
    _ ≤ (B*t)^(ν-1) * t :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm0.le hd (sub_nonneg.mpr hv.le)) ht.le
    _ = _ := by
      rw [Real.mul_rpow hb0.le ht.le, mul_assoc, ← Real.rpow_add_one ht.ne', sub_add_cancel]

/-- At the unit baseline, agreement on the all-low audit alone gives a
positive lower bound proportional to M-1. No independence of the seed
beyond the displayed product law is required. -/
theorem bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (k : ℕ) (B M ν α ε : ℝ)
    (hb : 1 < B) (hm : 1 < M) (hv : 1 < ν) (he : 0 < ε)
    (he' : ε < 1-1/B) (ha : α < (1-1/B-ε)^k)
    (hl : Measurable l) (hu : Measurable u) (hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (honest : ∀ p ∈ Ioc (1/B) (1/B+ε),
      (1-p)+p*M^ν ≤ B^(ν-1)*(1+p*(M-1))^ν →
      ∃ (L U : (Fin k → ℝ) × Ω → ℝ),
        ((trials k).prod μ).real {z | ¬ (L z ≤ 1+p*(M-1) ∧ 1+p*(M-1) ≤ U z)} ≤ α ∧
        ∀ x ∈ Set.pi univ (fun _ : Fin k => Ioo 0 (1-p)), ∀ ω,
          L (x,ω) = l ω ∧ U (x,ω) = u ω) :
    0 < 1-α/(1-1/B-ε)^k ∧
    ε*(M-1)*(1-α/(1-1/B-ε)^k) ≤ ∫ ω, max (u ω-l ω) 0 ∂μ := by
  let a := 1+(1/B)*(M-1)
  let b := 1+(1/B+ε)*(M-1)
  have he0 := sub_pos.mpr he'
  have hn := pow_pos he0 k
  have hM := sub_pos.mpr hm
  have eq : b-a = ε*(M-1) := by unfold b a; ring
  have hab : a ≤ b := sub_nonneg.mp (eq.symm ▸ (mul_pos he hM).le : 0 ≤ b-a)
  refine ⟨sub_pos.mpr ((div_lt_one hn).mpr ha), ?_⟩
  rw [← eq]
  refine TailBridge.segment μ l u a b _ hab hl hu hi ?_
  intro t ht
  let p := (t-1)/(M-1)
  have hp : p ∈ Ioc (1/B) (1/B+ε) := by
    obtain ⟨h1,h2⟩ := ht
    dsimp [a,b] at h1 h2
    exact ⟨(lt_div_iff₀ hM).mpr (by linarith), (div_le_iff₀ hM).mpr (by linarith)⟩
  have hp0 : 0 < p := (one_div_pos.mpr (zero_lt_one.trans hb)).trans hp.1
  have hp1 : p < 1 := by linarith [hp.2]
  have hpt : 1+p*(M-1) = t := by
    unfold p
    rw [div_mul_cancel₀ _ hM.ne']
    ring
  obtain ⟨L,U,hmss,hagree⟩ := honest p hp (support B M p ν hb hm hp.1.le hp1.le hv).2
  rw [hpt] at hmss
  let D := Set.pi univ (fun _ : Fin k => Ioo 0 (1-p))
  let C := {ω | l ω ≤ t ∧ t ≤ u ω}
  have hC : MeasurableSet C :=
    (measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const hu)
  have sub : D ×ˢ Cᶜ ⊆ {z | ¬ (L z ≤ t ∧ t ≤ U z)} := by
    rintro ⟨x,ω⟩ ⟨hx,hw⟩
    obtain ⟨hx1,hx2⟩ := hagree x hx ω
    change ¬ (L (x,ω) ≤ t ∧ t ≤ U (x,ω))
    rw [hx1,hx2]
    exact hw
  have h := (measureReal_mono sub (measure_ne_top ((trials k).prod μ) _)).trans hmss
  have hD : (trials k).real D = (1-p)^k :=
    allLow k _ (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
  rw [measureReal_prod_prod,hD] at h
  have lo : 1-1/B-ε ≤ 1-p := by linarith [hp.2]
  have high := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he0.le lo k)
    (measureReal_nonneg (μ := μ) (s := Cᶜ))).trans h
  rw [measureReal_compl hC, measureReal_univ_eq_one, mul_comm] at high
  have h' := (le_div_iff₀ hn).mpr high
  change _ ≤ μ.real C
  linarith
end Strict17
