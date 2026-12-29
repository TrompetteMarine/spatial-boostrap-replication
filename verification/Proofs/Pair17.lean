import Release
import Mathlib.Probability.Variance
import Mathlib.Tactic.FieldSimp
/-! I016, Theorem 2. A hidden bilinear direction permits arbitrary
prescribed totals. A common rare switch and an additional random tag
then couple all fields outside the audited subset without data loss.
The estimates apply to the joint release of quadratic forms and a
single audited aggregate. -/
open MeasureTheory
namespace Pair17
variable {E I : Type} [AddCommGroup E] [Module ℝ E]

theorem rescale (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (x z : E)
    (hs : ∀ i v w, K i v w = K i w v)
    (hk : ∀ i, K i x z = 0) (hscore : g x * g z ≠ 0) (a b : ℝ) :
    let y := ((a+b)/(2*g x)) • x
    let w := ((b-a)/(2*g z)) • z
    g (y-w) = a ∧ g (y+w) = b ∧
    ∀ i, K i (y-w) (y-w) = K i (y+w) (y+w) := by
  intro y w
  obtain ⟨hx,hz⟩ := mul_ne_zero_iff.mp hscore
  have hy : g y = (a+b)/2 := by
    rw [show y = ((a+b)/(2*g x)) • x from rfl, map_smul, smul_eq_mul]
    field_simp
    ring
  have hw : g w = (b-a)/2 := by
    rw [show w = ((b-a)/(2*g z)) • z from rfl, map_smul, smul_eq_mul]
    field_simp
    ring
  refine ⟨by rw [map_sub,hy,hw]; ring, by rw [map_add,hy,hw]; ring, ?_⟩
  intro i
  exact (ReleaseAudit.flip (K i) x z ((a+b)/(2*g x)) ((b-a)/(2*g z))
    (hk i) ((hs i z x).trans (hk i))).symm

theorem zeroOne (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (x z : E) (hs : ∀ i v w, K i v w = K i w v)
    (hk : ∀ i, K i x z = 0) (hscore : g x * g z ≠ 0) :
    let u₀ := (1/(2*g x)) • x - (1/(2*g z)) • z
    let u₁ := (1/(2*g x)) • x + (1/(2*g z)) • z
    g u₀ = 0 ∧ g u₁ = 1 ∧ ∀ i, K i u₀ u₀ = K i u₁ u₁ := by
  simpa only [zero_add, sub_zero] using rescale K g x z hs hk hscore 0 1

/-- Only failure of the rank-one condition is needed for a hidden pair. -/
theorem fromFailure [Fintype I] (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (hs : ∀ i v w, K i v w = K i w v)
    (bad : ¬ ∀ x, (g x) • g ∈ Submodule.span ℝ (Set.range fun i => K i x))
    (a b : ℝ) :
    ∃ u v : E, g u = a ∧ g v = b ∧ ∀ i, K i u u = K i v v := by
  have sym : ∀ v w, g.smulRight g v w = g.smulRight g w v := by
    intro v w
    exact mul_comm (g v) (g w)
  have no : ¬∀ y w, (∀ i, K i y y = K i w w) → g y * g y = g w * g w :=
    fun h => bad ((ReleaseAudit.perField K (g.smulRight g) hs sym).mp h)
  obtain ⟨y,hy⟩ := not_forall.mp no
  obtain ⟨w,hw⟩ := not_forall.mp hy
  obtain ⟨he,hne⟩ := _root_.not_imp.mp hw
  have hk (i : I) : K i (y+w) (y-w) = 0 := by
    simp only [map_add, map_sub, LinearMap.add_apply]
    linarith only [he i, hs i y w]
  have hscore : g (y+w) * g (y-w) ≠ 0 := by
    rw [map_add,map_sub]
    intro h
    apply hne
    linarith only [h]
  exact ⟨_,_,rescale K g (y+w) (y-w) hs hk hscore a b⟩

/-- Arbitrary common scalings include a random sign and the rare amplitude.
A tag chooses the hidden alternative only at a rare coordinate. -/
theorem unchanged {J : Type} (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (s : Finset J) (u v : E) (base : J → E)
    (scale : J → ℝ) (rare tag : J → Bool)
    (he : ∀ i, K i u u = K i v v) (hn : ∀ j ∈ s, rare j = false) :
    let X := fun j => if rare j then scale j • u else base j
    let Y := fun j => if rare j then scale j • (if tag j then v else u) else base j
    ((fun j i => K i (X j) (X j)), ∑ j ∈ s, (g (X j))^2) =
    ((fun j i => K i (Y j) (Y j)), ∑ j ∈ s, (g (Y j))^2) := by
  intro X Y
  apply Prod.ext
  · funext j i
    cases hr : rare j <;> cases ht : tag j <;>
      simp [X,Y,hr,ht,map_smul,he]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [X,Y,hn j hj]

/-- No independence is needed for this part of the coupling. Only the k
audited switches affect the probability that the observed data differ. -/
theorem rareBound {J Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (s : Finset J) (u v : E) (base : Ω → J → E)
    (scale : Ω → J → ℝ) (rare tag : Ω → J → Bool) (e : ℝ)
    (he : ∀ i, K i u u = K i v v)
    (hr : ∀ j ∈ s, μ.real {ω | rare ω j = true} ≤ e) :
    let X := fun ω j => if rare ω j then scale ω j • u else base ω j
    let Y := fun ω j => if rare ω j then scale ω j • (if tag ω j then v else u) else base ω j
    μ.real {ω | ((fun j i => K i (X ω j) (X ω j)), ∑ j ∈ s, (g (X ω j))^2) ≠
      ((fun j i => K i (Y ω j) (Y ω j)), ∑ j ∈ s, (g (Y ω j))^2)} ≤ (s.card:ℝ)*e := by
  intro X Y
  let A (j : J) := {ω | rare ω j = true}
  refine le_trans (b := μ.real (⋃ j ∈ s, A j)) (measureReal_mono ?_) ?_
  · intro ω hd
    by_contra h
    apply hd
    apply unchanged K g s u v (base ω) (scale ω) (rare ω) (tag ω) he
    intro j hj
    cases hm : rare ω j with
    | false => rfl
    | true => exact (h (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,hm⟩⟩)).elim
  · refine (measureReal_biUnion_finset_le s A).trans ?_
    calc
      _ ≤ ∑ _j ∈ s, e := Finset.sum_le_sum hr
      _ = (s.card:ℝ)*e := by simp

/-- Coverage transfer for a common decision rule, including shared auxiliary
randomness. To use the result for a confidence interval, fix the alternative
parameter value and take covers to test whether that value belongs. -/
theorem transfer {T Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → T) (covers : Ω → T → Prop) (α d : ℝ)
    (hd : μ.real {ω | X ω ≠ Y ω} ≤ d) (hb : μ.real {ω | ¬covers ω (Y ω)} ≤ α) :
    1 - α - d ≤ μ.real {ω | covers ω (X ω)} := by
  let C := {ω | covers ω (X ω)}
  let B := {ω | ¬covers ω (Y ω)}
  let D := {ω | X ω ≠ Y ω}
  have sub : Set.univ ⊆ C ∪ (B ∪ D) := by
    intro ω _
    by_cases hw : X ω = Y ω
    · by_cases hy : covers ω (Y ω)
      · exact Or.inl (show covers ω (X ω) by rwa [hw])
      · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hw)
  have hu : 1 ≤ μ.real C + (μ.real B + μ.real D) := by
    rw [← measureReal_univ_eq_one (μ := μ)]
    exact (measureReal_mono sub).trans ((measureReal_union_le C (B ∪ D)).trans
      (add_le_add le_rfl (measureReal_union_le B D)))
  change 1 - α - d ≤ μ.real C
  change μ.real D ≤ d at hd
  change μ.real B ≤ α at hb
  linarith only [hd,hb,hu]

end Pair17
