import LawBridge
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Metric Set MeasureTheory
namespace GapBridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type} [Fintype I]

/-- Attainment of the paper's maximum by compact hypograph, also when the
dimension of the span jumps. The linear score can be any continuous form. -/
theorem attained [Nontrivial E] (K : I → E →ₗ[ℝ] E) (g : E) (l : E →L[ℝ] ℝ) :
    let V := fun x => Submodule.span ℝ (range fun i => K i x)
    let G := fun x => |l x| * infDist g (V x : Set E)
    ∃ x, ‖x‖ = 1 ∧ ∀ y, ‖y‖ = 1 → G y ≤ G x := by
  intro V G
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let U := sphere (0:E) 1
  let T (a : I → ℝ) : Set (E × ℝ) := {z | z.2 ≤ |l z.1| * dist g (∑ i, a i • K i z.1)}
  let A := (U ×ˢ Icc (0:ℝ) (‖l‖ * ‖g‖)) ∩ (⋂ a, T a)
  have hc : IsCompact A := by
    refine ((isCompact_sphere _ _).prod isCompact_Icc).inter_right (isClosed_iInter ?_)
    intro a
    refine isClosed_le continuous_snd (((l.continuous.comp continuous_fst).abs).mul
      (continuous_const.dist (continuous_finset_sum _ ?_)))
    intro i _
    exact ((K i).continuous_of_finiteDimensional.comp continuous_fst).const_smul (a i)
  have mem (y : E) (hy : ‖y‖ = 1) : (y,G y) ∈ A := by
    refine ⟨⟨by simpa [U,mem_sphere] using hy, ?_⟩,mem_iInter.mpr ?_⟩
    · have h : |l y| ≤ ‖l‖ := by simpa [hy, Real.norm_eq_abs] using l.le_opNorm y
      have h' : infDist g (V y : Set E) ≤ ‖g‖ := by
        simpa using (infDist_le_dist_of_mem (x := g) (s := (V y : Set E)) (V y).zero_mem)
      exact ⟨mul_nonneg (abs_nonneg _) infDist_nonneg,
        mul_le_mul h h' infDist_nonneg (norm_nonneg _)⟩
    · intro a
      exact mul_le_mul_of_nonneg_left
        (infDist_le_dist_of_mem (s := (V y : Set E))
          ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a,rfl⟩)) (abs_nonneg _)
  have hub (z : E × ℝ) (hz : z ∈ A) : z.2 ≤ G z.1 := by
    have hu (w : E) (hw : w ∈ V z.1) : z.2 ≤ |l z.1| * dist g w := by
      obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
      rw [← ha]
      exact mem_iInter.mp hz.2 a
    rcases (abs_nonneg (l z.1)).eq_or_lt with h|h
    · have h0 := hu 0 (V z.1).zero_mem
      dsimp [G]
      rw [← h,zero_mul] at h0 ⊢
      exact h0
    dsimp [G]
    rw [mul_comm, ← div_le_iff₀ h]
    by_contra! hh
    obtain ⟨w,hw,he⟩ := (infDist_lt_iff (s := (V z.1 : Set E)) ⟨0,(V z.1).zero_mem⟩).mp hh
    exact not_lt_of_ge (hu w hw) (by rw [mul_comm];exact (lt_div_iff₀ h).mp he)
  obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (x := (0:E)) (r := 1) |>.mpr zero_le_one
  have hh : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn ⟨_,mem x hh⟩ continuous_snd.continuousOn
  exact ⟨p.1,by simpa [U,mem_sphere] using hp.1.1,fun y hy =>
    (hmax (mem y hy)).trans (hub p hp)⟩

omit [Fintype I] in
/-- Zero maximum iff the rank-one range condition holds, on all of E. -/
theorem zeroCriterion (K : I → E →ₗ[ℝ] E) (g : E) (l : E →L[ℝ] ℝ) (x : E)
    (_hx : ‖x‖ = 1) :
    let V := fun x => Submodule.span ℝ (range fun i => K i x)
    let G := fun x => |l x| * infDist g (V x : Set E)
    (∀ y, ‖y‖ = 1 → G y ≤ G x) → (G x = 0 ↔ ∀ y, l y • g ∈ V y) := by
  intro V G hm
  have hs (y : E) : G y = 0 ↔ l y • g ∈ V y := by
    by_cases hz : l y = 0
    · simp [G,hz]
    · have ha := ((V y).closed_of_finiteDimensional.mem_iff_infDist_zero
        (x := g) ⟨0,(V y).zero_mem⟩)
      rw [(V y).smul_mem_iff hz, show G y = |l y| * infDist g (V y : Set E) from rfl,
          mul_eq_zero, or_iff_right (abs_ne_zero.mpr hz)]
      exact ha.symm
  refine ⟨fun h y => ?_,fun h => (hs x).mpr (h x)⟩
  by_cases hy : y = 0
  · simp [hy]
  let r : ℝ := ‖y‖⁻¹
  have hr : r ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hy)
  have hu : ‖r • y‖ = 1 := by simp [r,norm_smul,hy]
  have hw := (hs (r • y)).mp (le_antisymm ((hm _ hu).trans_eq h)
    (mul_nonneg (abs_nonneg _) infDist_nonneg))
  have sub : V (r • y) ≤ V y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change K i (r • y) ∈ V y
    rw [map_smul]
    exact (V y).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [map_smul, smul_assoc] at hw
  exact ((V y).smul_mem_iff hr).mp (sub hw)


/-- Compose the law-level result with the maximum. R embeds vectors as
linear functionals and l = R g. Taking the Riesz embedding gives precisely
the squared linear score and the self-adjoint window kernels. -/
theorem identification [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (R : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hr : Function.Injective R)
    (g : E) (l : E →L[ℝ] ℝ) (hl : ∀ y, R g y = l y)
    (K : I → E →ₗ[ℝ] E) (hs : ∀ i x y, R (K i x) y = R (K i y) x) :
    let V := fun x => Submodule.span ℝ (range fun i => K i x)
    let G := fun x => |l x| * infDist g (V x : Set E)
    ∃ x, ‖x‖ = 1 ∧ (∀ y, ‖y‖ = 1 → G y ≤ G x) ∧
    ((∀ μ ν : Measure E, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable (fun y => ‖y‖^2) μ → Integrable (fun y => ‖y‖^2) ν →
      (∫ y, y ∂μ) = 0 → (∫ y, y ∂ν) = 0 →
      μ.map (fun y i => R (K i y) y) = ν.map (fun y i => R (K i y) y) →
      (∫ y, (l y)^2 ∂μ) = ∫ y, (l y)^2 ∂ν) ↔ G x = 0) := by
  intro V G
  obtain ⟨x,hx,hmax⟩ := attained K g l
  refine ⟨x,hx,hmax,?_⟩
  let B : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ := fun i => R.comp (K i)
  let P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := R.comp (l.toLinearMap.smulRight g)
  have he (y z : E) : P y z = l y * l z := by
    change R (l y • g) z = _
    rw [map_smul, LinearMap.smul_apply, hl,smul_eq_mul]
  have hP (y z : E) : P y z = P z y := by rw [he,he,mul_comm]
  have hd (y : E) : P y y = l y ^ 2 := by rw [he,sq]
  have ident := LawBridge.population B P hs hP
  simp only [hd] at ident
  refine ident.trans (Iff.trans ?_ (zeroCriterion K g l x hx hmax).symm)
  apply forall_congr'
  intro y
  rw [Submodule.mem_span_range_iff_exists_fun,Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  change (∑ i, c i • R (K i y)) = R (l y • g) ↔ _
  rw [← show R (∑ i, c i • K i y) = (∑ i, c i • R (K i y)) by simp,hr.eq_iff]


open scoped InnerProductSpace
theorem euclidean {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    (K : I → V →ₗ[ℝ] V) (g : V) (hs : ∀ i x y, ⟪K i x,y⟫_ℝ = ⟪K i y,x⟫_ℝ) :
    let G := fun x => |⟪g,x⟫_ℝ| * infDist g (Submodule.span ℝ (range fun i => K i x) : Set V)
    ∃ x, ‖x‖ = 1 ∧ (∀ y, ‖y‖ = 1 → G y ≤ G x) ∧
    ((∀ μ ν : Measure V, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
     Integrable (fun y => ‖y‖^2) μ → Integrable (fun y => ‖y‖^2) ν →
     (∫ y, y ∂μ) = 0 → (∫ y, y ∂ν) = 0 →
     μ.map (fun y i => ⟪K i y,y⟫_ℝ) = ν.map (fun y i => ⟪K i y,y⟫_ℝ) →
     (∫ y, ⟪g,y⟫_ℝ^2 ∂μ) = ∫ y, ⟪g,y⟫_ℝ^2 ∂ν) ↔ G x = 0) := by
  have inj : Function.Injective (innerₗ V) := by
    intro x y he
    have hh := DFunLike.congr_fun he (x-y)
    change ⟪x,x-y⟫_ℝ = ⟪y,x-y⟫_ℝ at hh
    have hh2 : ⟪x-y,x-y⟫_ℝ = 0 := by rw [inner_sub_left,hh,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh2)
  exact identification (innerₗ V) inj g (innerSL ℝ g) (fun _ => rfl) K hs

end GapBridge
