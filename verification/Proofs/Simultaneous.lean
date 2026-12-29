import Calibration17
import Paired
import Coverage

/-! Section 5.2. The observable H is the array of unstandardized squared
half-differences. Each marginal mixture law is stated before integrating out
the auxiliary normal. Neither the fields nor the pairs at different scales
are assumed independent of one another. -/
open Finset MeasureTheory ProbabilityTheory

namespace Simultaneous
variable {Ω : Type} [MeasurableSpace Ω]

noncomputable def lap (u : ℝ) : ℝ :=
  ∫ t : ℝ, (Real.sqrt (1 + 2*u*t^2))⁻¹ ∂gaussianReal 0 1

noncomputable def cutoff (j : ℕ) (u β : ℝ) : ℝ :=
  (Real.log β / (j:ℝ) - Real.log (lap u)) / u

noncomputable def coeff (m : ℕ) (β : ℝ) : ℝ :=
  2 * (Real.sqrt (Real.log (2/β) / m) + Real.log (2/β) / m)

noncomputable def radius {m : ℕ} (H : Fin (m/2) → Ω → ℝ) (u β : ℝ) (ω : Ω) : ℝ :=
  coeff m β * Real.sqrt ((∑ i, H i ω) / ((m/2:ℕ):ℝ)) / Real.sqrt (cutoff (m/2) u β)

noncomputable def scale {I : Type} [Fintype I] (z : I → Ω → ℝ) (d : I → ℝ) (F : ℝ)
    (x : Ω) : ℝ := ∑ i, (d i ^ 2/F ^ 2)*(z i x)^2

/-- Law of a nonnegative difference after squaring and standardizing.
The second normal coordinate is independent under the product measure. -/
def Mixture (μ : Measure Ω) (D : Ω → ℝ) (F : ℝ) : Prop :=
  ∃ (n : ℕ) (z : Fin n → Ω → ℝ) (d : Fin n → ℝ),
    (∑ i, d i ^ 2) = F ^ 2 ∧ (∀ i, Measurable (z i)) ∧
    (∀ i, μ.map (z i) = gaussianReal 0 1) ∧
    μ.map D = (μ.prod (gaussianReal 0 1)).map (fun p => scale z d F p.1 * p.2^2)

/-- The known-scale concentration inequality and the distributional
conditions on the disjoint pairs. An almost surely constant reading has
an exact mean and requires no division by F. -/
def Inputs (μ : Measure Ω) {m : ℕ} (U : Ω → ℝ) (H : Fin (m/2) → Ω → ℝ) (a u β : ℝ) : Prop :=
  0 < m/2 ∧ 0 < u ∧ 0 < cutoff (m/2) u β ∧
  Measurable U ∧ (∀ i, Measurable (H i)) ∧ (∀ i ω, 0 ≤ H i ω) ∧
  ((∀ᵐ ω ∂μ, U ω = a) ∨ ∃ F : ℝ, 0 < F ∧
    μ.real {ω | coeff m β * F < |U ω - a|} ≤ β ∧
    iIndepFun (fun i ω => H i ω / F^2) μ ∧
    (∀ i, Mixture μ (fun ω => H i ω / F^2) F))

/-- Integrating one independent standard normal gives the conditional
Laplace formula. Jensen then removes the unknown spectrum. -/
theorem transform (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ) (F u : ℝ)
    (hf : 0 < F) (hu : 0 < u) (hm : Measurable D) (hw : Mixture μ D F) :
    (∫ ω, Real.exp (-u * D ω) ∂μ) ≤ lap u := by
  obtain ⟨n,z,d,hd,hz,hl,he⟩ := hw
  let G := gaussianReal 0 1
  let X (p : Ω × ℝ) := scale z d F p.1 * p.2^2
  have hs (x : Ω) : 0 ≤ scale z d F x := sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have mx : Measurable X := by unfold X scale; fun_prop
  let f (t : ℝ) := Real.exp (-u*t)
  have mf : Measurable f := by unfold f; fun_prop
  have hi : Integrable (fun p => f (X p)) (μ.prod G) := by
    refine (integrable_const (1:ℝ)).mono' (mf.comp mx).aestronglyMeasurable ?_
    apply ae_of_all
    intro p
    have hp : 0 ≤ X p := mul_nonneg (hs _) (sq_nonneg _)
    change ‖Real.exp (-u*X p)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp)
  change μ.map D = (μ.prod G).map X at he
  change (∫ ω, f (D ω) ∂μ) ≤ lap u
  rw [← integral_map hm.aemeasurable mf.aestronglyMeasurable, he,
      integral_map mx.aemeasurable mf.aestronglyMeasurable, integral_prod _ hi]
  refine le_trans (le_of_eq ?_) (Calibration17.gaussianMix μ z d F u hf hu hd hz hl)
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let a := scale z d F x
  have hx : 2*((-u*a)/1) < 1 := by
    have ha : 0 ≤ a := hs x
    nlinarith
  have h := (SensorSquare.square (-u*a) 1 hx).2
  change (∫ t, Real.exp (-u * (a * t^2)) ∂gaussianReal 0 1) = (Real.sqrt (1+2*u*a))⁻¹
  simpa only [div_one, mul_assoc, show 1 - 2 * (-u*a) = 1+2*u*a by ring] using h

/-- Exact choice of the logarithmic cutoff in the paper. -/
theorem budget (j : ℕ) (u β : ℝ) (hj : 0 < j) (hu : 0 < u) (hb : 0 < β) :
    lap u ^ j ≤ Real.exp (-u*(j * cutoff j u β)) * β := by
  have hl : 0 ≤ lap u := integral_nonneg fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  rcases hl.eq_or_lt with h|h
  · rw [← h,zero_pow hj.ne']
    positivity
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hq : -u*(j * cutoff j u β) + Real.log β = (j:ℝ)*Real.log (lap u) := by
    unfold cutoff
    field_simp
    ring
  exact le_of_eq (by
    calc
      _ = Real.exp ((j:ℝ)*Real.log (lap u)) := by rw [Real.exp_nat_mul, Real.exp_log h]
      _ = _ := by rw [← hq, Real.exp_add, Real.exp_log hb])

private theorem oneSample (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ}
    (U : Ω → ℝ) (H : Fin (m/2) → Ω → ℝ) (a u β : ℝ)
    (hb : 0 < β) (hb' : β ≤ 1) (h : Inputs μ (m := m) U H a u β) :
    μ.real {ω | radius (m := m) H u β ω < |U ω - a|} ≤ 2*β := by
  obtain ⟨hj,hu,hq,_,hm,hn,h⟩ := h
  have hc : 0 ≤ coeff m β := by
    have hl := Real.log_nonneg ((one_le_div hb).mpr (show β ≤ 2 by linarith))
    unfold coeff
    positivity
  rcases h with he | ⟨F,hf,ht,hi,hL⟩
  · have hh : μ.real {ω | radius (m := m) H u β ω < |U ω - a|} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null ?_ (ae_iff.mp he)
      intro ω hw hEq
      change radius (m := m) H u β ω < |U ω - a| at hw
      rw [hEq,sub_self,abs_zero] at hw
      exact (not_lt.mpr (div_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) hw
    exact hh.le.trans (by positivity)
  let D := fun i ω => H i ω / F^2
  have dm (i) : Measurable (D i) := (hm i).div_const _
  have dn (i ω) : 0 ≤ D i ω := div_nonneg (hn i ω) (sq_nonneg _)
  have he (ω) : coeff m β * F *
      Real.sqrt ((∑ i, D i ω) / (((m/2:ℕ):ℝ)*cutoff (m/2) u β)) =
      radius (m := m) H u β ω := by
    let j : ℝ := ((m/2:ℕ):ℝ)
    let q := cutoff (m/2) u β
    let A := ∑ i, H i ω
    have hj' : 0 < j := by unfold j; exact_mod_cast hj
    have hq' : 0 < q := hq
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => hn i ω
    have hs : (∑ i, D i ω) / (j*q) = (A/j)/q/F^2 := by
      simp only [D, ← Finset.sum_div, A]
      field_simp
      exact Or.inl (mul_comm _ _)
    change coeff m β * F * Real.sqrt ((∑ i, D i ω) / (j*q)) =
        coeff m β * Real.sqrt (A/j) / Real.sqrt q
    rw [hs, Real.sqrt_div (by positivity), Real.sqrt_sq hf.le,Real.sqrt_div (by positivity)]
    field_simp
    ring
  have hcvg := PairAudit.cover μ D U u (cutoff (m/2) u β) (lap u) β F (coeff m β) a
    hj hu hq hf.le hc hi dm dn (fun i => transform μ _ F u hf hu (dm i) (hL i))
    (budget _ _ _ hj hu hb) ht
  simpa only [he] using hcvg

/-- The nonnegative intersection may be empty. Coverage uses the signed
bias bound and the two marginal calibration conditions at each scale. -/
theorem coverage {S : Type} [Fintype S] [Nonempty S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m n : ℕ) (T A : S → Ω → ℝ) (HT : S → Fin (m/2) → Ω → ℝ)
    (HA : S → Fin (n/2) → Ω → ℝ) (t a b u v : S → ℝ) (θ α : ℝ)
    (hθ : 0 ≤ θ) (ha : 0 < α) (ha' : α ≤ 1)
    (hd : ∀ s, |θ - t s - a s| ≤ b s) :
    let β := α / (4 * Fintype.card S)
    let r := fun s ω => radius (m := m) (HT s) (u s) β ω + radius (m := n) (HA s) (v s) β ω + b s
    (∀ s, Inputs μ (m := m) (T s) (HT s) (t s) (u s) β) →
    (∀ s, Inputs μ (m := n) (A s) (HA s) (a s) (v s) β) →
    1-α ≤ μ.real {ω | θ ∈ Set.Ici 0 ∩ (⋂ s, Set.Icc (T s ω + A s ω - r s ω)
        (T s ω + A s ω + r s ω))} := by
  intro β r hT hA
  have hcard : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β ≤ 1 := by
    unfold β
    exact (div_le_one (by positivity)).mpr (by linarith)
  let B (s : S) := {ω | radius (m := m) (HT s) (u s) β ω < |T s ω - t s|} ∪
      {ω | radius (m := n) (HA s) (v s) β ω < |A s ω - a s|}
  have bad : μ.real (⋃ s, B s) ≤ α := by
    refine (measureReal_iUnion_fintype_le B).trans ?_
    calc
      _ ≤ ∑ _s : S, (2*β + 2*β) := by
        apply Finset.sum_le_sum
        intro s _
        exact (measureReal_union_le _ _).trans (add_le_add
          (oneSample μ (m := m) _ _ _ _ _ hβ hβ' (hT s))
          (oneSample μ (m := n) _ _ _ _ _ hβ hβ' (hA s)))
      _ = α := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,β]
        field_simp
        ring
  let G := {ω | θ ∈ Set.Ici 0 ∩ (⋂ s, Set.Icc (T s ω + A s ω - r s ω)
        (T s ω + A s ω + r s ω))}
  have hs : Set.univ ⊆ G ∪ (⋃ s, B s) := by
    intro ω _
    apply or_iff_not_imp_right.mpr
    intro h
    refine ⟨hθ,Set.mem_iInter.mpr ?_⟩
    intro s
    have he : ω ∉ B s := fun hw => h (Set.mem_iUnion.mpr ⟨s,hw⟩)
    have ht : |T s ω - t s| ≤ radius (m := m) (HT s) (u s) β ω := le_of_not_gt (fun hl => he (Or.inl hl))
    have hx : |A s ω - a s| ≤ radius (m := n) (HA s) (v s) β ω := le_of_not_gt (fun hl => he (Or.inr hl))
    have hboth : |T s ω + A s ω - θ| ≤ r s ω := by
      unfold r
      rw [add_comm (T s ω) (A s ω), add_comm (radius (m := m) _ _ _ _) (radius (m := n) _ _ _ _)]
      exact SensorCover.radius _ _ _ _ _ _ _ _ hx ht (hd s)
    obtain ⟨hh,hj⟩ := abs_le.mp hboth
    exact ⟨by linarith, by linarith⟩
  have h := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  rw [measureReal_univ_eq_one] at h
  change 1-α ≤ μ.real G
  linarith
end Simultaneous
