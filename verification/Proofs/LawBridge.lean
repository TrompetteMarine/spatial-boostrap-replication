import Release
import Mathlib.Probability.Variance
import Mathlib.Analysis.InnerProductSpace.Projection
open MeasureTheory Set Metric
open scoped ENNReal
namespace LawBridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {I : Type} [Fintype I]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Images of quadratic sublevel sets need not be closed. Countably many compact
balls suffice, so the set used to compare the two laws is measurable. -/
theorem sublevel (Q : E → I → ℝ) (W : E → ℝ) (hq : Continuous Q) (hw : Continuous W)
    (c : ℝ) : MeasurableSet (Q '' {x | W x ≤ c}) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have he : Q '' {x | W x ≤ c} =
      ⋃ n : ℕ, Q '' (closedBall 0 (n:ℝ) ∩ {x | W x ≤ c}) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
      exact mem_iUnion.mpr ⟨n,x,⟨mem_closedBall.mpr hn.le,hx⟩,rfl⟩
    · intro hz
      obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp hz
      exact ⟨x,hx.2,rfl⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (((isCompact_closedBall (0:E) (n:ℝ)).inter_right
      (isClosed_le hw continuous_const)).image hq).measurableSet

theorem law (Q : E → I → ℝ) (W : E → ℝ) (hq : Continuous Q) (hw : Continuous W)
    (hf : ∀ y z, Q y = Q z → W y = W z)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : μ.map Q = ν.map Q) : μ.map W = ν.map W := by
  apply Measure.ext_of_Iic
  intro c
  have hx : W ⁻¹' Iic c = Q ⁻¹' (Q '' {x | W x ≤ c}) := by
    ext x
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    · rintro ⟨y,hy,hyx⟩
      change W x ≤ c
      exact (hf y x hyx) ▸ (show W y ≤ c from hy)
  rw [Measure.map_apply hw.measurable measurableSet_Iic, Measure.map_apply hw.measurable measurableSet_Iic,
    hx, ← Measure.map_apply hq.measurable (sublevel Q W hq hw c), he,
    Measure.map_apply hq.measurable (sublevel Q W hq hw c)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem contQuad (P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Continuous fun x => P x x := by
  let L : E →ₗ[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap.comp P
  exact L.continuous_of_finiteDimensional.clm_apply continuous_id

theorem fair (x : E) :
   IsProbabilityMeasure ((1/2:ℝ≥0∞) • (Measure.dirac x + Measure.dirac (-x))) ∧
   Integrable (fun y : E => ‖y‖^2) ((1/2:ℝ≥0∞) • (Measure.dirac x + Measure.dirac (-x))) ∧
   (∫ y, y ∂((1/2:ℝ≥0∞) • (Measure.dirac x + Measure.dirac (-x)))) = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨⟨?_⟩, (integrable_dirac.add_measure integrable_dirac).smul_measure ((ENNReal.div_lt_top (by simp) (by norm_num)).ne), ?_⟩
  · rw [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _),
        Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_add, mul_one, ENNReal.add_halves]
  · rw [integral_smul_measure, integral_add_measure integrable_dirac integrable_dirac,
        integral_dirac, integral_dirac, add_neg_cancel,smul_zero]

/-- Joint-law identification over all centred finite-second-moment fields. -/
theorem population
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ i x y, K i x y = K i y x) (hp : ∀ x y, P x y = P y x) :
   (∀ μ ν : Measure E, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable (fun x => ‖x‖^2) μ → Integrable (fun x => ‖x‖^2) ν →
    (∫ x, x ∂μ) = 0 → (∫ x, x ∂ν) = 0 →
    μ.map (fun x i => K i x x) = ν.map (fun x i => K i x x) →
    (∫ x, P x x ∂μ) = ∫ x, P x x ∂ν) ↔
    ∀ x, P x ∈ Submodule.span ℝ (range fun i => K i x) := by
  let Q : E → I → ℝ := fun x i => K i x x
  have hq : Continuous Q := continuous_pi fun i => contQuad (K i)
  have hw := contQuad P
  rw [← ReleaseAudit.perField K P hs hp]
  constructor
  · intro test x y he
    let r : E → Measure E := fun u => (1/2:ℝ≥0∞) • (Measure.dirac u + Measure.dirac (-u))
    have hneg (u : E) : Q (-u) = Q u := by ext i; simp [Q]
    have hobs : (r x).map Q = (r y).map Q := by
      have hh : Q x = Q y := funext he
      simp only [r,Measure.map_smul,Measure.map_add _ _ hq.measurable,
        Measure.map_dirac hq.measurable,hneg,hh]
    have ht (u : E) : (∫ z, P z z ∂r u) = P u u := by
      simp only [r,integral_smul_measure, integral_add_measure integrable_dirac integrable_dirac,
        integral_dirac,map_neg,LinearMap.neg_apply,neg_neg,smul_eq_mul, ENNReal.toReal_div,
        ENNReal.toReal_one,ENNReal.toReal_ofNat]
      ring
    rw [← ht x, ← ht y]
    exact test (r x) (r y) (fair x).1 (fair y).1 (fair x).2.1 (fair y).2.1
      (fair x).2.2 (fair y).2.2 hobs
  · intro h μ ν im in' _ _ _ _ he
    have hl := law Q _ hq hw (fun y z hy => h y z (congrFun hy)) μ ν he
    exact (integral_map hw.measurable.aemeasurable (measurable_id.aestronglyMeasurable)).symm.trans
      ((congrArg (fun r : Measure ℝ => ∫ t, id t ∂r) hl).trans
        (integral_map hw.measurable.aemeasurable (measurable_id.aestronglyMeasurable)))

end LawBridge
