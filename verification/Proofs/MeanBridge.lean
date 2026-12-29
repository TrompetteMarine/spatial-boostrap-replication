import Fraction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Integration

/-! A scalar centered von Bahr--Esseen inequality for finite independent sums,
with the constant two used throughout I013. -/
namespace MeanBridge
open MeasureTheory ProbabilityTheory Finset
noncomputable section

def slope (p x : ℝ) : ℝ :=
  if 0 ≤ x then p*x^(p-1) else -(p*(-x)^(p-1))

/-- The nonnegative tangent inequality gives the needed form of Young's bound. -/
theorem tangent (x y p : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 < p) :
    p*x^(p-1)*y ≤ (p-1)*x^p + y^p := by
  have hp0 : 0 < p := by linarith
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [Real.zero_rpow (by linarith : p-1 ≠ 0), Real.zero_rpow hp0.ne',
      Real.rpow_nonneg hy p]
  have h1 := one_add_mul_self_le_rpow_one_add
    (by linarith [div_nonneg hy hx] : -1 ≤ y/x-1) hp.le
  rw [show 1+(y/x-1) = y/x by ring, Real.div_rpow hy hx] at h1
  have h2 := (le_div_iff₀ (Real.rpow_pos_of_pos h p)).mp h1
  rw [Real.rpow_sub_one h.ne']
  rw [show (1+p*(y/x-1))*x^p = p*(x^p/x)*y - (p-1)*x^p by ring] at h2
  linarith

theorem remainderNonneg (x y p : ℝ) (hx : 0 ≤ x) (hp : 1 < p) (h2 : p ≤ 2) :
    |x+y|^p ≤ x^p + p*x^(p-1)*y + 2*|y|^p := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p-1 := by linarith
  have hq' : p-1 ≤ 1 := by linarith
  have hxp := Real.rpow_nonneg hx p
  have hya : |y|^(p-1)*|y| = |y|^p := by
    rw [← Real.rpow_add_one' (abs_nonneg y) (by linarith),sub_add_cancel]
  have hyy := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (abs_nonneg y) p)
  rcases le_or_gt 0 (x+y) with h|h
  · rw [abs_of_nonneg h]
    have ht := tangent (x+y) x p h hx hp
    have hu : (x+y)^(p-1)*(x+y) = (x+y)^p := by
      rw [← Real.rpow_add_one' h (by linarith),sub_add_cancel]
    have hg : (x+y)^(p-1)*y ≤ x^(p-1)*y + |y|^p := by
      rcases le_or_gt 0 y with hy|hy
      · rw [abs_of_nonneg hy] at hya ⊢
        have ha := mul_le_mul_of_nonneg_right (Real.rpow_add_le_add_rpow hx hy hq.le hq') hy
        linarith
      · rw [abs_of_neg hy] at hya ⊢
        have hb := Real.rpow_add_le_add_rpow h (neg_nonneg.mpr hy.le) hq.le hq'
        rw [show x+y + -y = x by ring] at hb
        have ha := mul_le_mul_of_nonneg_right hb (neg_nonneg.mpr hy.le)
        linarith
    have hh := mul_le_mul_of_nonneg_left hg hp0.le
    have hmul := congrArg (fun z : ℝ => p*z) hu
    dsimp at hmul
    linarith
  · have hy : y < 0 := by linarith
    have ha : |x+y| ≤ |y| := by rw [abs_of_neg h,abs_of_neg hy]; linarith
    have hb := Real.rpow_le_rpow (abs_nonneg (x+y)) ha hp0.le
    have ht := tangent x |y| p hx (abs_nonneg y) hp
    rw [abs_of_neg hy] at ht hb ⊢
    linarith [mul_le_mul_of_nonneg_right h2 hxp]

/-- The two-sided scalar linearization, with no symmetry assumption on the noise. -/
theorem remainder (x y p : ℝ) (hp : 1 < p) (h2 : p ≤ 2) :
    |x+y|^p ≤ |x|^p + slope p x * y + 2*|y|^p := by
  rcases le_or_gt 0 x with hx|hx
  · rw [slope, if_pos hx, abs_of_nonneg hx]
    exact remainderNonneg x y p hx hp h2
  · rw [slope, if_neg (not_le.mpr hx), abs_of_neg hx]
    have h := remainderNonneg (-x) (-y) p (by linarith) hp h2
    rw [← neg_add, abs_neg, abs_neg] at h
    linarith


theorem slopeBound (x y p : ℝ) (hp : 1 < p) :
    |slope p x * y| ≤ (p-1)*|x|^p + |y|^p := by
  have ha : |slope p x| = p*|x|^(p-1) := by
    unfold slope
    split
    · next hx => rw [abs_of_nonneg hx, abs_of_nonneg (by positivity)]
    · next hx => rw [abs_neg,abs_of_neg (not_le.mp hx),abs_of_nonneg (by
        have : 0 < -x := by linarith
        positivity)]
  rw [abs_mul, ha]
  exact tangent _ _ _ (abs_nonneg x) (abs_nonneg y) hp

/-- A new independent, centred summand increases the moment by at most twice
its own moment. Integrability of the product and of the sum follows as well. -/
theorem step {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (p : ℝ) (hp : 1 < p) (h2 : p ≤ 2)
    (hx : Measurable X) (hy : Measurable Y) (hi : IndepFun X Y μ)
    (he : (∫ ω, Y ω ∂μ) = 0)
    (hxp : Integrable (fun ω => |X ω|^p) μ)
    (hyp : Integrable (fun ω => |Y ω|^p) μ) :
    Integrable (fun ω => |X ω+Y ω|^p) μ ∧
    (∫ ω, |X ω+Y ω|^p ∂μ) ≤ (∫ ω, |X ω|^p ∂μ) + 2 * ∫ ω, |Y ω|^p ∂μ := by
  have hs : Measurable (slope p) := by
    exact Measurable.ite (measurableSet_le measurable_const measurable_id')
      (measurable_const.mul (measurable_id'.pow measurable_const))
      (measurable_const.mul (measurable_id'.neg.pow measurable_const)).neg
  have hsi : IndepFun (slope p ∘ X) Y μ := hi.comp hs measurable_id
  have hprod : Integrable (fun ω => slope p (X ω) * Y ω) μ := by
    refine ((hxp.const_mul (p-1)).add hyp).mono'
      (((hs.comp hx).mul hy).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact slopeBound _ _ _ hp
  have hc : (∫ ω, slope p (X ω) * Y ω ∂μ) = 0 := by
    have hh := hsi.integral_mul' (hs.comp hx).aestronglyMeasurable hy.aestronglyMeasurable
    rw [he,mul_zero] at hh
    exact hh
  have hm : Integrable (fun ω => |X ω|^p + slope p (X ω) * Y ω + 2*|Y ω|^p) μ :=
    (hxp.add hprod).add (hyp.const_mul 2)
  have hu : Integrable (fun ω => |X ω+Y ω|^p) μ := by
    refine hm.mono' ((continuous_abs.measurable.comp (hx.add hy)).pow measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact remainder _ _ _ hp h2
  refine ⟨hu, (integral_mono hu hm (fun ω => remainder (X ω) (Y ω) p hp h2)).trans ?_⟩
  have hh := integral_add (hxp.add hprod) (hyp.const_mul 2)
  simp only [Pi.add_apply] at hh
  rw [hh, integral_add hxp hprod,
    hc, add_zero, integral_const_mul]

/-- Scalar von Bahr--Esseen inequality for independent, centred variables. -/
theorem vonBahrEsseen {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset I) (X : I → Ω → ℝ) (p : ℝ) (hp : 1 < p) (h2 : p ≤ 2)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hv : ∀ i, Integrable (fun ω => |X i ω|^p) μ) :
    Integrable (fun ω => |∑ i ∈ s, X i ω|^p) μ ∧
    (∫ ω, |∑ i ∈ s, X i ω|^p ∂μ) ≤ 2 * ∑ i ∈ s, ∫ ω, |X i ω|^p ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | @insert i s hnot ih =>
    have hix : IndepFun (fun ω => ∑ j ∈ s, X j ω) (X i) μ := by
      have hf : (fun ω => ∑ j ∈ s, X j ω) = ∑ j ∈ s, X j := by
        funext ω
        rw [Finset.sum_apply]
      rw [hf]
      exact hi.indepFun_finset_sum_of_not_mem hm hnot
    obtain ⟨hi',hb⟩ := step μ _ _ p hp h2 (s.measurable_sum fun j _ => hm j)
      (hm i) hix (he i) ih.1 (hv i)
    simp_rw [Finset.sum_insert hnot, add_comm (X i _)]
    refine ⟨hi', ?_⟩
    linarith only [hb,ih.2]

/-- The expected p-th absolute moment of a centered average, with a bound M on
each summand's p-th absolute moment. -/
theorem average {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset I) (X : I → Ω → ℝ) (p M : ℝ) (hp : 1 < p) (h2 : p ≤ 2)
    (hs : 0 < s.card) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hv : ∀ i, Integrable (fun ω => |X i ω|^p) μ)
    (hb : ∀ i, (∫ ω, |X i ω|^p ∂μ) ≤ M) :
    Integrable (fun ω => |(∑ i ∈ s, X i ω) / s.card|^p) μ ∧
    (∫ ω, |(∑ i ∈ s, X i ω) / s.card|^p ∂μ) ≤ 2*M/(s.card:ℝ)^(p-1) := by
  obtain ⟨hit,ht⟩ := vonBahrEsseen μ s X p hp h2 hm hi he hv
  have hn : (0:ℝ) < s.card := by exact_mod_cast hs
  have hsum : (∑ i ∈ s, ∫ ω, |X i ω|^p ∂μ) ≤ (s.card:ℝ)*M := by
    simpa only [sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=s) (fun i _ => hb i)
  simp_rw [abs_div, abs_of_pos hn, Real.div_rpow (abs_nonneg _) hn.le]
  refine ⟨hit.div_const _, ?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (ht.trans
    (mul_le_mul_of_nonneg_left hsum (by norm_num))) (Real.rpow_nonneg hn.le p)).trans_eq ?_
  rw [Real.rpow_sub_one hn.ne',div_div_eq_mul_div]
  ring

/-- The per-sample radius used in Proposition 3, with error probability η. -/
theorem radius {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset I) (X : I → Ω → ℝ)
    (p K η : ℝ) (hp : 1 < p) (h2 : p ≤ 2) (hk : 0 < K) (hη : 0 < η)
    (hs : 0 < s.card) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hv : ∀ i, Integrable (fun ω => |X i ω|^p) μ)
    (hb : ∀ i, (∫ ω, |X i ω|^p ∂μ) ≤ K^p) :
    μ.real {ω | (2/η)^(1/p)*K/(s.card:ℝ)^(1-1/p) < |(∑ i ∈ s, X i ω)/s.card|} ≤ η := by
  obtain ⟨ht,hu⟩ := average μ s X p (K^p) hp h2 hs hm hi he hv hb
  exact SensorFraction.radius μ _ s.card p η K (by exact_mod_cast hs) hp hη hk ht hu

/-- Theorem 3's normalized observations. Here Z is nonnegative with mean one
and M bounds its p-th moment, e.g. M = B^(p-1). -/
theorem normalized {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset I) (Z : I → Ω → ℝ)
    (p M : ℝ) (hp : 1 < p) (h2 : p ≤ 2) (hs : 0 < s.card)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hn : ∀ i ω, 0 ≤ Z i ω) (hint : ∀ i, Integrable (Z i) μ)
    (he : ∀ i, (∫ ω, Z i ω ∂μ) = 1)
    (hv : ∀ i, Integrable (fun ω => (Z i ω)^p) μ)
    (hb : ∀ i, (∫ ω, (Z i ω)^p ∂μ) ≤ M) :
    Integrable (fun ω => |(∑ i ∈ s, Z i ω) / s.card - 1|^p) μ ∧
    (∫ ω, |(∑ i ∈ s, Z i ω) / s.card - 1|^p ∂μ) ≤
      2*(1+M)/(s.card:ℝ)^(p-1) := by
  let X (i : I) (ω : Ω) := Z i ω - 1
  have hm' (i : I) : Measurable (X i) := (hm i).sub measurable_const
  have hi' : iIndepFun X μ := hi.comp (fun _ z => z-1)
    (fun _ => measurable_id'.sub measurable_const)
  have he' (i : I) : (∫ ω, X i ω ∂μ) = 0 := by
    unfold X
    rw [integral_sub (hint i) (integrable_const _),he i]
    simp
  have bound (i : I) (ω : Ω) : |X i ω|^p ≤ 1 + (Z i ω)^p := by
    have hp0 : 0 ≤ p := by linarith
    have hz := hn i ω
    unfold X
    rcases le_total (Z i ω) 1 with h|h
    · have h0 := Real.rpow_le_rpow (abs_nonneg (Z i ω - 1))
        (by rw [abs_le]; constructor <;> linarith : |Z i ω - 1| ≤ 1) hp0
      rw [Real.one_rpow] at h0
      exact h0.trans (le_add_of_nonneg_right (Real.rpow_nonneg hz _))
    exact (Real.rpow_le_rpow (abs_nonneg (Z i ω - 1))
        (by rw [abs_le]; constructor <;> linarith : |Z i ω - 1| ≤ Z i ω) hp0).trans
      (le_add_of_nonneg_left zero_le_one)
  have hv' (i : I) : Integrable (fun ω => |X i ω|^p) μ := by
    refine ((integrable_const (1:ℝ)).add (hv i)).mono'
      ((continuous_abs.measurable.comp (hm' i)).pow measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact bound i ω
  have hb' (i : I) : (∫ ω, |X i ω|^p ∂μ) ≤ 1+M := by
    have h := integral_mono (hv' i) ((integrable_const (1:ℝ)).add (hv i)) (bound i)
    simp only [Pi.add_apply, integral_add (integrable_const (1:ℝ)) (hv i),
      integral_const,measureReal_univ_eq_one,one_smul] at h
    linarith only [h,hb i]
  have ha := average μ s X p (1+M) hp h2 hs hm' hi' he' hv' hb'
  have hn' : (0:ℝ) < s.card := by exact_mod_cast hs
  have hm0 (ω : Ω) : (∑ i ∈ s, X i ω) / s.card = (∑ i ∈ s, Z i ω) / s.card - 1 := by
    unfold X
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div,div_self hn'.ne']
  simpa only [hm0] using ha


/-- The probability input for Net.operatorTail, now derived from independent
centered observations and their single-observation moment bound. -/
theorem block {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset I) (X : I → Ω → ℝ)
    (p K m d t : ℝ) (hp : 1 < p) (h2 : p ≤ 2) (hk : 0 < K)
    (hm0 : 0 < m) (hd : 0 < d) (ht : 0 < t)
    (hs : 0 < s.card) (hg : m ≤ 2*d*s.card)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hv : ∀ i, Integrable (fun ω => |X i ω|^p) μ)
    (hb : ∀ i, (∫ ω, |X i ω|^p ∂μ) ≤ K^p) :
    μ.real {ω | t * (K * (d/m)^(1-1/p)) < |(∑ i ∈ s, X i ω)/s.card|} ≤ 4/t^p := by
  obtain ⟨hit,hu⟩ := average μ s X p (K^p) hp h2 hs hm hi he hv hb
  exact SensorFraction.block μ _ m d s.card p t K hm0 hd (by exact_mod_cast hs)
    hg hp h2 ht hk hit hu

end
end MeanBridge
