import TailBridge
/-! I013 Theorem 3. In the lower experiment W equals 1 off the rare event,
and equals 0 or M on that event with conditional success probability v.
A sufficient finite-sample size restriction replaces “for large h”. -/
open MeasureTheory Set
namespace LowerBridge
noncomputable section

noncomputable def freq (h : ℕ) (α : ℝ) : ℝ := ((1-α)/2)/(h:ℝ)
noncomputable def gap (p B : ℝ) : ℝ := (B^(p-1)-1)/2
noncomputable def height (p B e : ℝ) : ℝ := (gap p B/e)^(1/p)

/-- The amplitude allocates precisely half of the excess moment budget. -/
theorem budget (p B e : ℝ) (hp : 1 < p) (hB : 1 < B) (he : 0 < e) :
    0 < height p B e ∧ e * (height p B e)^p = gap p B := by
  have hd : 0 < gap p B := half_pos (sub_pos.mpr (Real.one_lt_rpow hB (sub_pos.mpr hp)))
  have hp0 := zero_lt_one.trans hp
  unfold height
  refine ⟨Real.rpow_pos_of_pos (div_pos hd he) _, ?_⟩
  rw [← Real.rpow_mul (div_pos hd he).le, div_mul_cancel₀ _ hp0.ne',
    Real.rpow_one, mul_div_cancel₀ _ he.ne']

/-- The actual weighted pth moment of the three-atom law obeys (6.1)
simultaneously for all mixture parameters v. -/
theorem admissible (p B e v : ℝ) (hp : 1 < p) (hB : 1 < B) (he : 0 < e)
    (he' : e < 1) (hv : v ∈ Icc (0:ℝ) 1) (hs : B^(p-1)*p*e ≤ gap p B) :
    let M := height p B e
    0 < 1-e+v*(e*M) ∧
    1-e+e*v*M^p ≤ B^(p-1)*(1-e+v*(e*M))^p := by
  obtain ⟨hM,hg⟩ := budget p B e hp hB he
  have h0 := sub_pos.mpr he'
  have h1 := mul_nonneg hv.1 (mul_pos he hM).le
  have h2 := Real.rpow_le_rpow h0.le (le_add_of_nonneg_right h1) (zero_lt_one.trans hp).le
  have ht := one_add_mul_self_le_rpow_one_add (s := -e) (by linarith) hp.le
  rw [← sub_eq_add_neg] at ht
  have hb := Real.rpow_pos_of_pos (zero_lt_one.trans hB) (p-1)
  have hlo := mul_le_mul_of_nonneg_left (ht.trans h2) hb.le
  have hh : e*v*(height p B e)^p ≤ gap p B := by
    rw [mul_comm e v, mul_assoc, hg]
    exact mul_le_of_le_one_left (hg ▸ mul_nonneg he.le (Real.rpow_nonneg hM.le _)) hv.2
  refine ⟨add_pos_of_pos_of_nonneg h0 h1, le_trans ?_ hlo⟩
  unfold gap at hs hh
  linarith

/-- Exact h dependence of the length of the segment of competing means. -/
theorem scale (h : ℕ) (p B α : ℝ) (hh : 0 < h) (hp : 1 < p) (hB : 1 < B)
    (ha : α < 1) :
    freq h α * height p B (freq h α) =
      (gap p B)^(1/p)*((1-α)/2)^(1-1/p)/(h:ℝ)^(1-1/p) := by
  have hd : 0 < gap p B := half_pos (sub_pos.mpr (Real.one_lt_rpow hB (sub_pos.mpr hp)))
  have hc := half_pos (sub_pos.mpr ha)
  have hn : 0 < (h:ℝ) := by exact_mod_cast hh
  have he : 0 < freq h α := div_pos hc hn
  calc
    _ = (gap p B)^(1/p)*(freq h α)^(1-1/p) := by
      unfold height
      rw [Real.div_rpow hd.le he.le, Real.rpow_sub he, Real.rpow_one]
      ring
    _ = _ := by
      unfold freq
      rw [Real.div_rpow hc.le hn.le, mul_div_assoc]

/-- Explicit lower rate from the coupled alternatives. Only the transfer
from data-law honesty and the switches to the coupled reports is a premise.
The moment check, segment integration and rate calculation are proved. -/
theorem lowerRate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (h : ℕ) (p B α : ℝ)
    (hh : 0 < h) (hp : 1 < p) (hB : 1 < B) (ha : 0 < α) (ha' : α < 1)
    (hs : B^(p-1)*p*freq h α ≤ gap p B)
    (hl : Measurable l) (hu : Measurable u)
    (hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (hc : let e := freq h α
          let M := height p B e
          ∀ v ∈ Ioc (0:ℝ) 1, 0 < 1-e+v*(e*M) →
            1-e+e*v*M^p ≤ B^(p-1)*(1-e+v*(e*M))^p →
            ∃ (l' u' : Ω → ℝ) (D : Fin h → Set Ω),
              1-α ≤ μ.real {ω | l' ω ≤ 1-e+v*(e*M) ∧ 1-e+v*(e*M) ≤ u' ω} ∧
              (∀ i, μ.real (D i) ≤ e) ∧
              (∀ ω, (∀ i, ω ∉ D i) → l ω = l' ω ∧ u ω = u' ω)) :
    ((1-α)/2 * (gap p B)^(1/p)*((1-α)/2)^(1-1/p))/(h:ℝ)^(1-1/p) ≤
      (∫ ω, max (u ω - l ω) 0 ∂μ)/(1-freq h α) := by
  have hn : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hn0 := zero_lt_one.trans_le hn
  have hpos := half_pos (sub_pos.mpr ha')
  have he : 0 < freq h α := div_pos hpos hn0
  have he' : freq h α < 1 := (div_lt_one hn0).mpr (by linarith)
  have hM := (budget p B _ hp hB he).1
  have ha0 : 1-α-h*freq h α = (1-α)/2 := by
    unfold freq
    rw [mul_div_cancel₀ _ hn0.ne']
    ring
  have hb := TailBridge.rareDrawLower μ l u h (freq h α) (height p B (freq h α)) α
    he he' hM hl hu hi (by
      intro v hv
      obtain ⟨h0,h1⟩ := admissible p B (freq h α) v hp hB he he' ⟨hv.1.le, hv.2⟩ hs
      exact hc v hv h0 h1)
  rw [ha0] at hb
  refine le_trans ?_ hb
  calc
    _ = (freq h α * height p B (freq h α))*((1-α)/2) := by
      rw [scale h p B α hh hp hB ha']
      ring
    _ ≤ _ := (le_div_iff₀ (sub_pos.mpr he')).mpr
      (mul_le_of_le_one_right (mul_pos (mul_pos he hM) hpos).le (sub_le_self _ he.le))

end
end LowerBridge
