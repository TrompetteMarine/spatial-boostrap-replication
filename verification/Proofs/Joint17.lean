import Pair17
import LowerBridge
/-! I016 theorem 2, the nonidentifying case. The finite-sample lower
bound uses actual window forms, one audited sum and a common (possibly
randomized) decision rule. Marginal masses and honesty on the alternative
family are hypotheses. No independence is needed for this implication.
The iid fair-sign Bernoulli construction supplies those hypotheses when
deducing the minimax bound in the manuscript. -/
open MeasureTheory Set LowerBridge
namespace Joint17
variable {E : Type} [AddCommGroup E] [Module ℝ E]
noncomputable section

noncomputable def draw (b u v : E) (M a : ℝ) (r t : Bool) : E :=
  if r then (a * Real.sqrt M) • (if t then v else u) else a • b

theorem drawEq (b u v : E) (M a : ℝ) (r t : Bool) :
    draw b u v M a r t = if r then (a * Real.sqrt M) • (if t then v else u) else a • b := rfl

noncomputable def observe {I J : Type} (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (s : Finset J) (X : J → E) : (J → I → ℝ) × ℝ :=
  ((fun j i => K i (X j) (X j)), ∑ j ∈ s, (g (X j))^2)

theorem observeEq {I J : Type} (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (s : Finset J) (X : J → E) :
    observe K g s X = ((fun j i => K i (X j) (X j)), ∑ j ∈ s, (g (X j))^2) := rfl

/-- The nonnegative squared total has all positive power moments, computable
from the masses of the two observable switch states with nonzero scores. -/
theorem scoreMoment {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : E →ₗ[ℝ] ℝ)
    (b u v : E) (M e t p : ℝ) (sgn : Ω → ℝ) (r z : Ω → Bool)
    (hb : g b = 1) (hu : g u = 0) (hv : g v = 1) (hM : 0 ≤ M) (hp : 0 < p)
    (hs : ∀ ω, sgn ω ^ 2 = 1) (hr : MeasurableSet {ω | r ω = true})
    (hz : MeasurableSet {ω | r ω = true ∧ z ω = true})
    (he : μ.real {ω | r ω = true} = e)
    (ht : μ.real {ω | r ω = true ∧ z ω = true} = e*t) :
    let W := fun ω => (g (draw b u v M (sgn ω) (r ω) (z ω)))^2
    Integrable (fun ω => W ω ^ p) μ ∧ (∫ ω, W ω ^ p ∂μ) = 1-e + e*t*M^p := by
  intro W
  let A := {ω | r ω = true}
  let C := {ω | r ω = true ∧ z ω = true}
  have hw : (fun ω => W ω ^ p) =
      fun ω => Aᶜ.indicator (fun _ => (1:ℝ)) ω + C.indicator (fun _ => M^p) ω := by
    funext ω
    cases h₁ : r ω <;> cases h₂ : z ω <;>
      simp [A,C,W,draw,h₁,h₂,map_smul,smul_eq_mul,hb,hu,hv,mul_pow,hs,
        Real.sq_sqrt hM, Real.zero_rpow hp.ne']
  have ia := (integrable_const (μ := μ) (1:ℝ)).indicator hr.compl
  have ic := (integrable_const (μ := μ) (M^p)).indicator hz
  change Integrable (fun ω => W ω ^ p) μ ∧
    (∫ ω, (fun y => W y ^ p) ω ∂μ) = 1-e + e*t*M^p
  rw [hw]
  refine ⟨ia.add ic, ?_⟩
  rw [integral_add ia ic, integral_indicator_const _ hr.compl,
    integral_indicator_const _ hz, measureReal_compl hr, measureReal_univ_eq_one,
    he,ht,smul_eq_mul,smul_eq_mul,mul_one]

/-- Every finite-mean-length rule honest on these alternatives has at least
the displayed relative expected length at the baseline. The observation
consists of all quadratic summaries and the sum over the image of A. -/
theorem jointRate {I J Ω Z : Type} [MeasurableSpace Ω] {h : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) (b x z : E) (A : Fin h ↪ J)
    (p B α : ℝ) (sgn : Ω → J → ℝ) (rare : Ω → J → Bool)
    (tag : ℝ → Ω → J → Bool) (seed : Ω → Z)
    (rule : Z → ((J → I → ℝ) × ℝ) → ℝ × ℝ)
    (hK : ∀ i v w, K i v w = K i w v) (hx : ∀ i, K i x z = 0)
    (hxz : g x * g z ≠ 0) (hb : g b = 1) (hh : 0 < h) (hp : 1 < p)
    (hB : 1 < B) (ha : 0 < α) (ha' : α < 1)
    (hs : B^(p-1)*p*freq h α ≤ gap p B) (hsign : ∀ ω j, sgn ω j ^ 2 = 1)
    (hzero : ∀ ω j, tag 0 ω j = false)
    (hm : ∀ j, MeasurableSet {ω | rare ω j = true})
    (hm' : ∀ t ∈ Ioc (0:ℝ) 1, ∀ j, MeasurableSet {ω | rare ω j = true ∧ tag t ω j = true})
    (hr : ∀ j, μ.real {ω | rare ω j = true} = freq h α)
    (ht : ∀ t ∈ Ioc (0:ℝ) 1, ∀ j, μ.real {ω | rare ω j = true ∧ tag t ω j = true} = freq h α*t) :
    let u := (1/(2*g x)) • x - (1/(2*g z)) • z
    let v := (1/(2*g x)) • x + (1/(2*g z)) • z
    let X := fun t ω j => draw b u v (height p B (freq h α)) (sgn ω j) (rare ω j) (tag t ω j)
    let W := fun t j ω => (g (X t ω j))^2
    let D := fun t ω => rule (seed ω) (observe K g (Finset.univ.map A) (X t ω))
    Measurable (fun ω => (D 0 ω).1) → Measurable (fun ω => (D 0 ω).2) →
    Integrable (fun ω => max ((D 0 ω).2 - (D 0 ω).1) 0) μ →
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ θ : ℝ, 0 < θ →
      (∀ j, Integrable (W t j) μ ∧ (∫ ω, W t j ω ∂μ) = θ ∧
        Integrable (fun ω => (W t j ω)^p) μ ∧ (∫ ω, (W t j ω)^p ∂μ) ≤ B^(p-1)*θ^p) →
      1-α ≤ μ.real {ω | (D t ω).1 ≤ θ ∧ θ ≤ (D t ω).2}) →
    (∀ j, (∫ ω, W 0 j ω ∂μ) = 1-freq h α) ∧
    ((1-α)/2 * (gap p B)^(1/p)*((1-α)/2)^(1-1/p))/(h:ℝ)^(1-1/p) ≤
     (∫ ω, max ((D 0 ω).2 - (D 0 ω).1) 0 ∂μ)/(1-freq h α) := by
  intro u v X W D hl hu hi honest
  obtain ⟨h0,h1,hq⟩ := Pair17.zeroOne K g x z hK hx hxz
  let e := freq h α
  let M := height p B e
  have he : 0 < e := div_pos (half_pos (sub_pos.mpr ha')) (by exact_mod_cast hh)
  have hM : 0 ≤ M := (budget p B e hp hB he).1.le
  have moments (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) (j : J) (q : ℝ) (hq' : 0 < q) :
      Integrable (fun ω => (W t j ω)^q) μ ∧
      (∫ ω, (W t j ω)^q ∂μ) = 1-e+e*t*M^q := by
    refine scoreMoment μ g b u v M e t q (fun ω => sgn ω j) (fun ω => rare ω j)
      (fun ω => tag t ω j) hb h0 h1 hM hq' (fun ω => hsign ω j) (hm j) ?_ (hr j) ?_
    · rcases ht'.1.eq_or_lt with heq|hpos
      · rw [← heq]; simp [hzero]
      · exact hm' t ⟨hpos,ht'.2⟩ j
    · rcases ht'.1.eq_or_lt with heq|hpos
      · rw [← heq]; simp [hzero]
      · exact ht t ⟨hpos,ht'.2⟩ j
  constructor
  · intro j
    simpa only [Real.rpow_one, mul_zero, zero_mul, add_zero] using
      (moments 0 ⟨le_rfl,zero_le_one⟩ j 1 zero_lt_one).2
  apply lowerRate μ (fun ω => (D 0 ω).1) (fun ω => (D 0 ω).2) h p B α hh hp hB ha ha' hs hl hu hi
  intro _ _ t ht' hpos hadm
  refine ⟨fun ω => (D t ω).1, fun ω => (D t ω).2,
    fun i => {ω | rare ω (A i) = true}, ?_, fun i => (hr (A i)).le, ?_⟩
  · apply honest t ht' _ hpos
    intro j
    have hc : t ∈ Icc (0:ℝ) 1 := ⟨ht'.1.le, ht'.2⟩
    have hmean := moments t hc j 1 zero_lt_one
    simp only [Real.rpow_one] at hmean
    have hmoment := moments t hc j p (zero_lt_one.trans hp)
    refine ⟨hmean.1, ?_, hmoment.1, hmoment.2.le.trans hadm⟩
    exact hmean.2.trans (by rw [mul_comm e t, mul_assoc])
  · intro ω hn
    have hr' : ∀ j ∈ Finset.univ.map A, rare ω j = false := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      cases hj' : rare ω (A i) with
      | false => rfl
      | true => exact (hn i hj').elim
    have hobs : observe K g (Finset.univ.map A) (X 0 ω) =
        observe K g (Finset.univ.map A) (X t ω) := by
      have hbase : X 0 ω = fun j => if rare ω j then
          (sgn ω j * Real.sqrt M) • u else sgn ω j • b := by
        funext j
        simp [X,draw,M,e,hzero]
      rw [hbase]
      exact Pair17.unchanged K g (Finset.univ.map A) u v (fun j => sgn ω j • b)
        (fun j => sgn ω j * Real.sqrt M) (rare ω) (tag t ω) hq hr'
    have hD : D 0 ω = D t ω := congrArg (rule (seed ω)) hobs
    exact ⟨congrArg Prod.fst hD, congrArg Prod.snd hD⟩

end
end Joint17
