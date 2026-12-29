import Mathlib.Probability.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology
namespace HtBoundary

/-- Two atoms a and 1 give mean m and p-th moment at most m. The
positive low atom has probability strictly greater than 1-m. -/
theorem twoPoint (m t p : ℝ) (hm : 0 < m) (hm' : m < 1) (ht : 1 < t) (hp : 1 < p) :
    let a := m/t
    let r := (1-m)/(1-a)
    0 < r ∧ r < 1 ∧ (1-m) < r ∧ r*a+(1-r)*1 = m ∧
      r*a^p+(1-r)*1 ≤ m := by
  let a := m / t
  let r := (1-m)/(1-a)
  have ha : 0 < a := div_pos hm (zero_lt_one.trans ht)
  have ham : a < m := div_lt_self hm ht
  have hb : 0 < 1-a := sub_pos.mpr (ham.trans hm')
  have hr : 0 < r := div_pos (sub_pos.mpr hm') hb
  have hl : r < 1 := (div_lt_one hb).mpr (sub_lt_sub_left ham 1)
  have hh : 1-m < r := by
    apply (lt_div_iff₀ hb).mpr
    exact mul_lt_of_lt_one_right (sub_pos.mpr hm') (sub_lt_self 1 ha)
  have he : r*a+(1-r)*1 = m := by
    have hrm : r * (1-a) = 1-m := div_mul_cancel₀ _ hb.ne'
    linarith
  refine ⟨hr, hl, hh, he, ?_⟩
  have hap := Real.rpow_le_self_of_le_one ha.le (ham.trans hm').le hp.le
  exact (add_le_add (mul_le_mul_of_nonneg_left hap hr.le) le_rfl).trans he.le

/-- A fixed finite upper report on the all-low sample forces a strict
threshold, including when alpha equals the zero-atom mass to power k. -/
theorem det (m α U : ℝ) (k : ℕ) (hm : 0 < m) (hm' : m < 1) (hk : 0 < k)
    (h : ∀ t : ℝ, 1 < t → U < t → ((1-m)/(1-m/t))^k ≤ α) :
    (1-m)^k < α := by
  let t := max 1 U + 1
  have ht : 1 < t := (le_max_left 1 U).trans_lt (lt_add_one _)
  have hu : U < t := (le_max_right 1 U).trans_lt (lt_add_one _)
  have hr : 1-m < (1-m)/(1-m/t) := (twoPoint m t 2 hm hm' ht one_lt_two).2.2.1
  exact (pow_lt_pow_left₀ hr (sub_nonneg.mpr hm'.le) hk.ne').trans_le (h t ht hu)

/-- At the boundary the conditional upper-tail probability on the
constant sample is at least m/t for every real t greater than one. -/
theorem length (m t δ : ℝ) (k : ℕ) (hm : 0 < m) (hm' : m < 1) (ht : 1 < t) (hk : 0 < k)
    (h : ((1-m)/(1-m/t))^k * (1-δ) ≤ (1-m)^k) : m/t ≤ δ := by
  have ha : 0 < m/t := div_pos hm (zero_lt_one.trans ht)
  have hb : 0 < 1-m/t := sub_pos.mpr ((div_lt_self hm ht).trans hm')
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hb k)] at h
  have hc : 1-δ ≤ (1-m/t)^k := by
    by_contra! hlt
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hlt (pow_pos (sub_pos.mpr hm') _))
  have hd := hc.trans (pow_le_of_le_one hb.le (sub_le_self 1 ha.le) hk.ne')
  linarith

/-- A real-valued report is eventually smaller than some threshold.
This uses continuity from below for outer probabilities, as in I006. -/
theorem noUpper {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (α a : ℝ) (ha : 0 < a)
    (h : ∀ t : ℝ, 1 < t → a * μ.real {ω | U ω < t} ≤ α) : a ≤ α := by
  let A : ℕ → Set Ω := fun n => {ω | U ω < (n : ℝ) + 2}
  have hm : Monotone A := by
    intro i j hij ω hw
    change U ω < (i : ℝ) + 2 at hw
    exact hw.trans_le (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have hall : (⋃ n, A n) = Set.univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro ω
    obtain ⟨n, hn⟩ := exists_nat_gt (U ω)
    exact ⟨n, hn.trans (lt_add_of_pos_right _ zero_lt_two)⟩
  have hf (n : ℕ) : μ.real (A n) ≤ α/a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact h (n+2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hg : 1 ≤ α/a := by
    have hpos : 0 ≤ α/a := measureReal_nonneg.trans (hf 0)
    rw [← measureReal_univ_eq_one (μ := μ), measureReal_def, ← hall]
    apply ENNReal.toReal_le_of_le_ofReal hpos
    rw [hm.measure_iUnion]
    exact iSup_le fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ (A n)) hpos).mpr (hf n)
  simpa only [one_mul] using (le_div_iff₀ ha).mp hg

/-- If undisturbed data retain probability r^k for every r below one,
no finite upper report can have a nontrivial uniform coverage level. -/
theorem contamination {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (α : ℝ) (k : ℕ)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∀ t : ℝ, 1 < t → r^k * μ.real {ω | U ω < t} ≤ α) :
    1 ≤ α := by
  have ht : Tendsto (fun r : ℝ => r^k) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ)^k)) :=
    (continuous_pow k).continuousWithinAt
  have hf : ∀ᶠ r in 𝓝[<] (1 : ℝ), r^k ≤ α := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact noUpper μ U α _ (pow_pos hr.1 k) (h r hr.1 hr.2)
  simpa only [one_pow] using le_of_tendsto ht hf

end HtBoundary
