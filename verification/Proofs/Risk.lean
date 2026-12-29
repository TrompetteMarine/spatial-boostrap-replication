import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Set
namespace SensorRisk

/-- Test from the estimate. The alternative experiment has a latent direction.
Only observation events must transfer from the null to the mixture. -/
theorem testing {Ω H T : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [PseudoMetricSpace T] (μ : Measure Ω) (η : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (obs : H → Ω) (alt : H → T) (x : T) (est : Ω → T) (δ ρ : ℝ)
    (hd : 0 < δ) (hg : ∀ z, δ ≤ dist x (alt z))
    (ht : ∀ A : Set Ω, MeasurableSet A → μ.real A ≤ η.real (obs ⁻¹' A) + ρ)
    (hm : MeasurableSet {ω | dist (est ω) x < δ/2})
    (h0 : Integrable (fun ω => dist (est ω) x) μ)
    (h1 : Integrable (fun z => dist (est (obs z)) (alt z)) η) :
    δ*(1-ρ)/4 ≤ max (∫ ω, dist (est ω) x ∂μ) (∫ z, dist (est (obs z)) (alt z) ∂η) := by
  let A := {ω | dist (est ω) x < δ/2}
  let B := {ω | δ/2 ≤ dist (est ω) x}
  let F := {z | δ/2 ≤ dist (est (obs z)) (alt z)}
  have sub : obs ⁻¹' A ⊆ F := by
    intro z hz
    change dist (est (obs z)) x < δ/2 at hz
    change δ/2 ≤ dist (est (obs z)) (alt z)
    have h := dist_triangle x (est (obs z)) (alt z)
    rw [dist_comm x (est (obs z))] at h
    linarith [hg z]
  have hall : A ∪ B = univ := Set.eq_univ_of_forall (fun ω => lt_or_ge (dist (est ω) x) (δ/2))
  have hc := measureReal_union_le (μ := μ) A B
  rw [hall, measureReal_univ_eq_one] at hc
  have ha : 1-ρ ≤ μ.real B + η.real F := by
    linarith [ht A hm, measureReal_mono (μ := η) sub]
  have hB : δ/2*μ.real B ≤ ∫ ω, dist (est ω) x ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun _ => dist_nonneg)) h0 _
  have hF : δ/2*η.real F ≤ ∫ z, dist (est (obs z)) (alt z) ∂η :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun _ => dist_nonneg)) h1 _
  generalize (∫ ω, dist (est ω) x ∂μ) = r at *
  generalize (∫ z, dist (est (obs z)) (alt z) ∂η) = s at *
  linarith [mul_le_mul_of_nonneg_left ha hd.le, le_max_left r s, le_max_right r s]

/-- At the null, simultaneous coverage of separated alternatives forces large diameter.
D can be any nonnegative integrable upper bound for the reported set's diameter. -/
theorem diameter {Ω H T : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [PseudoMetricSpace T] (μ : Measure Ω) (η : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (obs : H → Ω) (alt : H → T) (x : T) (I : Ω → Set T)
    (D : Ω → ℝ) (δ ρ α : ℝ) (hd : 0 < δ) (hg : ∀ z, δ ≤ dist x (alt z))
    (ht : ∀ A : Set Ω, MeasurableSet A → μ.real A ≤ η.real (obs ⁻¹' A) + ρ)
    (hm : MeasurableSet {ω | x ∈ I ω ∧ D ω < δ})
    (h0 : μ.real {ω | x ∉ I ω} ≤ α) (h1 : η.real {z | alt z ∉ I (obs z)} ≤ α)
    (heb : ∀ ω a b, a ∈ I ω → b ∈ I ω → dist a b ≤ D ω)
    (hn : ∀ ω, 0 ≤ D ω) (hi : Integrable D μ) :
    δ*(1-2*α-ρ) ≤ ∫ ω, D ω ∂μ := by
  let A := {ω | x ∈ I ω ∧ D ω < δ}
  let B := {ω | x ∉ I ω}
  let F := {ω | δ ≤ D ω}
  have sub : obs ⁻¹' A ⊆ {z | alt z ∉ I (obs z)} := by
    intro z hz hc
    exact not_lt_of_ge ((hg z).trans (heb _ _ _ hz.1 hc)) hz.2
  have hall : A ∪ B ∪ F = univ := by
    apply Set.eq_univ_of_forall
    intro ω
    by_cases hw : x ∈ I ω
    · rcases lt_or_ge (D ω) δ with h|h
      · exact Or.inl (Or.inl ⟨hw,h⟩)
      · exact Or.inr h
    · exact Or.inl (Or.inr hw)
  have hc := measureReal_union_le (μ := μ) (A ∪ B) F
  rw [hall, measureReal_univ_eq_one] at hc
  have hB : μ.real B ≤ α := h0
  have hA : μ.real A ≤ α+ρ := (ht A hm).trans
    (add_le_add_right ((measureReal_mono sub).trans h1) ρ)
  have hF : 1-2*α-ρ ≤ μ.real F := by linarith [measureReal_union_le (μ := μ) A B]
  exact (mul_le_mul_of_nonneg_left hF hd.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hi δ)

/-- Integrate the normalized error tail, proving integrability rather than assuming it.
The bound depends only on the exponent, uniformly over dimensions p ≥ 2. -/
theorem expected {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (R : Ω → ℝ) (ν : ℝ) (p : ℕ)
    (hv : 1 < ν) (hp : 2 ≤ p) (hm : Measurable R) (hn : ∀ ω, 0 ≤ R ω)
    (h : ∀ t : ℝ, 0 < t → μ.real {ω | t < R ω} ≤ (36*t^(-ν/2))^p) :
    Integrable R μ ∧ (∫ ω, R ω ∂μ) ≤ 1296 + 1296 * ((1296 : ℝ)^(1-ν)/(ν-1)) := by
  have htail (t : ℝ) (ht : 1296 < t) :
      μ.real {ω | t < R ω} ≤ 1296 * t^(-ν) := by
    have ht0 : 0 < t := by linarith
    have hsmall : 36 * t^(-ν/2) ≤ 1 := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t)
        (by linarith : -ν/2 ≤ -(1/2))
      refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 36)).trans ?_
      rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.sqrt_pos.mpr ht0)).mpr
      rw [one_mul]
      exact (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg t)).mp (by
        rw [Real.sq_sqrt ht0.le]
        linarith)
    refine ((h t ht0).trans (pow_le_pow_of_le_one
      (mul_nonneg (by norm_num) (Real.rpow_nonneg ht0.le _)) hsmall hp)).trans_eq ?_
    rw [mul_pow, pow_two (t ^ _), ← Real.rpow_add ht0,
      show -ν/2 + -ν/2 = -ν by ring]
    norm_num
  have hpos : (0:ℝ) < 1296 := by norm_num
  have hi : Integrable (fun t : ℝ => 1296 * t^(-ν)) (volume.restrict (Ioi 1296)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -ν < -1) hpos).const_mul 1296
  have heq : (∫ t in Ioi (1296:ℝ), 1296 * t^(-ν)) = 1296 * ((1296 : ℝ)^(1-ν)/(ν-1)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -ν < -1) hpos,
        show -ν+1 = -(ν-1) by ring, show -(ν-1) = 1-ν by ring,
        show (1-ν) = -(ν-1) by ring, neg_div_neg_eq]
  let Z := 1296 + 1296 * ((1296 : ℝ)^(1-ν)/(ν-1))
  have hZ : 0 ≤ Z := by
    unfold Z
    have := sub_pos.mpr hv
    positivity
  have hnn : 0 ≤ᵐ[μ] R := Filter.Eventually.of_forall hn
  have bound : (∫⁻ ω, ENNReal.ofReal (R ω) ∂μ) ≤ ENNReal.ofReal Z := by
    rw [lintegral_eq_lintegral_meas_lt μ hnn hm.aemeasurable, ← Ioc_union_Ioi_eq_Ioi hpos.le,
      Measure.restrict_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, lintegral_add_measure]
    have hnn' : 0 ≤ᵐ[volume.restrict (Ioi 1296)] (fun t : ℝ => 1296 * t^(-ν)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hpos.le (Real.rpow_nonneg (hpos.le.trans (le_of_lt ht)) _)
    have hhi := integral_nonneg_of_ae hnn'
    unfold Z
    rw [← heq, ENNReal.ofReal_add hpos.le hhi, ofReal_integral_eq_lintegral_ofReal hi hnn']
    apply add_le_add
    · refine (lintegral_mono (g:=fun _:ℝ => (1:ENNReal)) (fun t => prob_le_one)).trans ?_
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      simp
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← ofReal_measureReal (μ := μ) (s := {ω | t < R ω}) (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (htail t ht)
  have hfinite := lt_of_le_of_lt bound ENNReal.ofReal_lt_top
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).mpr hfinite⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hZ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
end SensorRisk
