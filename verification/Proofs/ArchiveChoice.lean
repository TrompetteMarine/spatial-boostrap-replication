import Scalar17
import Mathlib.Data.Finset.Lattice.Fold

/-! Theorem 3, scalar upper bound after conversion to observed readings.
The minimizing scale, cap decision, radii, and measurable rule are fixed
before the law. Each law need only supply the scores at the selected scale. -/
open MeasureTheory AuditBridge
namespace ArchiveChoice

theorem upper (S : Finset ℝ) (hne : S.Nonempty) (ν α C K n : ℝ)
    (mT mA : ℕ) (b d : ℝ → ℝ)
    (hp : 1 < ν) (hp2 : ν ≤ 2) (ha : 0 < α) (ha1 : α ≤ 1)
    (hc : 0 < C) (hk : 0 < K) (hn : 0 < n) (ht : 0 < mT) (har : 0 < mA)
    (hs : ∀ s ∈ S, 0 < s ∧ 0 ≤ b s ∧ 0 ≤ d s ∧ d s ≤ 36/11*b s) :
    let a := 1 - 1/ν
    let v := fun s => b s + C*s/Real.sqrt n/(mT:ℝ)^a
    let raw := C/(mA:ℝ)^a + S.inf' hne v
    let r := min C raw
    let M := max ((6/α)^(1/ν)*K) (36/11)
    ∃ s ∈ S, v s = S.inf' hne v ∧
    let R := (6/α)^(1/ν)*(K*C*s/Real.sqrt n)/(mT:ℝ)^a +
             (6/α)^(1/ν)*(K*C)/(mA:ℝ)^a + d s
    let E := fun z : ℝ × ℝ => if C ≤ raw then 0 else z.1 + z.2
    let L := fun z : ℝ × ℝ => if C ≤ raw then 0 else E z - R
    let U := fun z : ℝ × ℝ => if C ≤ raw then C else E z + R
    Measurable E ∧ Measurable L ∧ Measurable U ∧
    (∀ z, L z ≤ U z ∧ U z - L z ≤ 2*M*r) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T A : Sample μ ν) (θ : ℝ),
      0 ≤ θ → θ ≤ C → T.n = mT → A.n = mA →
      T.K ≤ K*C*s/Real.sqrt n → A.K ≤ K*C → |T.a + A.a - θ| ≤ d s →
      let X := fun ω => (avg T ω, avg A ω)
      let loss := fun ω => |E (X ω) - θ|
      let len := fun ω => U (X ω) - L (X ω)
      Measurable X ∧ Integrable loss μ ∧ (∫ ω, loss ω ∂μ) ≤ M*r ∧
      μ.real {ω | θ < L (X ω) ∨ U (X ω) < θ} ≤ α ∧
      Integrable len μ ∧ (∫ ω, len ω ∂μ) ≤ 2*M*r := by
  intro a v raw r M
  obtain ⟨s, hs', hmin⟩ := Finset.exists_mem_eq_inf' hne v
  obtain ⟨hs0,hb,hd0,hd⟩ := hs s hs'
  refine ⟨s, hs', hmin.symm, ?_⟩
  intro R E L U
  have hm : 36/11 ≤ M := le_max_right _ _
  have mx {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T A : Sample μ ν) :
      Measurable (fun ω => (avg T ω, avg A ω)) := by
    have m (B : Sample μ ν) : Measurable (avg B) :=
      (Finset.univ.measurable_sum (fun i _ => B.hm i)).div_const _
    exact (m T).prodMk (m A)
  by_cases cap : C ≤ raw
  · have he : E = fun _ => 0 := by funext z; simp [E, cap]
    have hl : L = fun _ => 0 := by funext z; simp [L, cap]
    have hu : U = fun _ => C := by funext z; simp [U, cap]
    have b1 : C ≤ M*r := by
      rw [show r = C from min_eq_left cap]
      exact le_mul_of_one_le_left hc.le (by linarith)
    have b2 : C ≤ 2*M*r := by rw [mul_assoc]; linarith
    rw [he,hl,hu]
    refine ⟨measurable_const, measurable_const, measurable_const,
      fun z => ⟨hc.le, by simpa only [sub_zero] using b2⟩, ?_⟩
    intro Ω i μ ip T A θ hθ hθC _ _ _ _ _ X loss len
    refine ⟨mx T A, integrable_const _, ?_, ?_, integrable_const _, ?_⟩
    · dsimp [loss]
      rw [integral_const, measureReal_univ_eq_one, one_smul, zero_sub, abs_neg, abs_of_nonneg hθ]
      exact hθC.trans b1
    · simp [not_lt.mpr hθ, not_lt.mpr hθC, ha.le]
    · dsimp [len]
      rw [integral_const,measureReal_univ_eq_one,one_smul,sub_zero]
      exact b2
  · have he : E = fun z => z.1 + z.2 := by funext z; simp [E, cap]
    have hl : L = fun z => z.1 + z.2 - R := by funext z; simp [L, cap, he]
    have hu : U = fun z => z.1 + z.2 + R := by funext z; simp [U, cap, he]
    let c := (6/α)^(1/ν)
    have cp : 0 < c := by unfold c; positivity
    have hr : 0 ≤ R := by unfold R; positivity
    have bound : R ≤ M*r := by
      have hck : c*K ≤ M := le_max_left _ _
      have h₁ := mul_le_mul_of_nonneg_right hck
        (show 0 ≤ C*s/Real.sqrt n/(mT:ℝ)^a by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hck
        (show 0 ≤ C/(mA:ℝ)^a by positivity)
      have h₃ := hd.trans (mul_le_mul_of_nonneg_right hm hb)
      have hr' : r = C/(mA:ℝ)^a + (b s + C*s/Real.sqrt n/(mT:ℝ)^a) :=
        (min_eq_right (not_le.mp cap).le).trans (congrArg (C/(mA:ℝ)^a + ·) hmin)
      rw [hr']
      calc
        R = c*K*(C*s/Real.sqrt n/(mT:ℝ)^a) + c*K*(C/(mA:ℝ)^a) + d s := by unfold R c; ring
        _ ≤ _ := (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)
    have b2 : 2*R ≤ 2*M*r := by rw [mul_assoc]; linarith
    rw [he,hl,hu]
    have m : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := measurable_fst.add measurable_snd
    refine ⟨m, m.sub measurable_const, m.add measurable_const,
      fun z => ⟨by dsimp only; linarith only [hr], by dsimp only; linarith only [b2]⟩, ?_⟩
    intro Ω i μ ip T A θ _ _ hT hA htK haK hδ X loss len
    obtain ⟨hi,hloss,hcov⟩ := Scalar17.archive μ ν α T A θ (d s) hp hp2 ha ha1 hδ
    have small : rad T α + rad A α + d s ≤ R := by
      unfold rad
      rw [hT,hA]
      exact add_le_add (add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htK cp.le) (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haK cp.le) (by positivity))) le_rfl
    have length : len = fun _ => 2 * R := by funext ω; unfold len; ring
    refine ⟨mx T A, hi, hloss.trans (small.trans bound), ?_, ?_, ?_⟩
    · refine le_trans (measureReal_mono ?_) hcov
      intro ω h
      change rad T α + rad A α + d s < |avg T ω + avg A ω - θ|
      change θ < avg T ω + avg A ω - R ∨ avg T ω + avg A ω + R < θ at h
      apply lt_of_le_of_lt small
      rcases h with h | h
      · exact lt_of_lt_of_le (by linarith : R < avg T ω + avg A ω - θ) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith : R < -(avg T ω + avg A ω - θ)) (neg_le_abs _)
    · rw [length]; exact integrable_const _
    · rw [length, integral_const,measureReal_univ_eq_one,one_smul]
      exact b2
end ArchiveChoice
