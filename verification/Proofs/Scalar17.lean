import AuditBridge
open MeasureTheory AuditBridge
namespace Scalar17

/-- Two observed arrays. No joint independence between the arrays is needed.
The asserted bias bound is a bound between the target and the sum of means. -/
theorem archive {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν α : ℝ) (T A : Sample μ ν) (θ b : ℝ)
    (hp : 1 < ν) (h2 : ν ≤ 2) (ha : 0 < α) (ha1 : α ≤ 1) (hb : |T.a + A.a - θ| ≤ b) :
    let R := rad T α + rad A α + b
    let loss := fun ω => |avg T ω + avg A ω - θ|
    Integrable loss μ ∧ (∫ ω, loss ω ∂μ) ≤ R ∧
    μ.real {ω | R < loss ω} ≤ α := by
  intro R loss
  obtain ⟨_,iT,hT,eT⟩ := AuditBridge.one μ ν α T hp h2 ha ha1
  obtain ⟨_,iA,hA,eA⟩ := AuditBridge.one μ ν α A hp h2 ha ha1
  have it : Integrable (fun ω => |avg T ω - T.a|) μ :=
    (iT.sub (integrable_const T.a)).abs
  have ia : Integrable (fun ω => |avg A ω - A.a|) μ :=
    (iA.sub (integrable_const A.a)).abs
  have il : Integrable loss μ := ((iT.add iA).sub (integrable_const θ)).abs
  have major (ω) : loss ω ≤ |avg T ω - T.a| + |avg A ω - A.a| + b := by
    unfold loss
    rw [show avg T ω + avg A ω - θ = (avg T ω - T.a) + (avg A ω - A.a) +
          (T.a + A.a - θ) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hb)
  refine ⟨il, ?_, ?_⟩
  · have ita : Integrable (fun ω => |avg T ω - T.a| + |avg A ω - A.a|) μ := it.add ia
    have ib : Integrable (fun ω => |avg T ω - T.a| + |avg A ω - A.a| + b) μ :=
      ita.add (integrable_const b)
    refine (integral_mono il ib major).trans ?_
    rw [integral_add ita (integrable_const b),integral_add it ia,
        integral_const,measureReal_univ_eq_one,one_smul]
    exact add_le_add (add_le_add eT eA) le_rfl
  · have common := (measureReal_union_le _ _).trans (add_le_add hT hA)
    apply le_trans _ (common.trans (by linarith : α/3+α/3 ≤ α))
    refine measureReal_mono ?_
    intro ω h
    change rad T α < |avg T ω - T.a| ∨ rad A α < |avg A ω - A.a|
    by_cases h₁ : rad T α < |avg T ω - T.a|
    · exact Or.inl h₁
    right
    apply lt_of_not_ge
    intro h₂
    exact (not_lt_of_ge ((major ω).trans (add_le_add
      (add_le_add (le_of_not_gt h₁) h₂) le_rfl))) h

/-- Deterministic rate for the two sample means with explicit constants. -/
theorem rates {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν α : ℝ) (T A : Sample μ ν) (C K s n b d : ℝ)
    (ha : 0 < α) (hc : 0 < C) (_hk : 0 < K) (hn : 0 < n) (hs : 0 < s) (hb : 0 ≤ b)
    (ht : T.K ≤ K*C*s/Real.sqrt n) (har : A.K ≤ K*C) (hd : d ≤ 36/11*b) :
    let a := 1 - 1/ν
    rad T α + rad A α + d ≤
    max ((6/α)^(1/ν)*K) (36/11) *
      (C/(A.n:ℝ)^a + (b + C*s/Real.sqrt n/(T.n:ℝ)^a)) := by
  intro a
  let c := (6/α)^(1/ν)
  let M := max (c*K) (36/11)
  have he : 0 < c := by unfold c; positivity
  have hmk : c*K ≤ M := le_max_left _ _
  have hmb : 36/11 ≤ M := le_max_right _ _
  have lt : rad T α ≤ M * (C*s/Real.sqrt n/(T.n:ℝ)^a) := by
    calc
      _ ≤ c * (K*C*s/Real.sqrt n) / (T.n:ℝ)^a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht he.le) (by positivity)
      _ = c*K * (C*s/Real.sqrt n/(T.n:ℝ)^a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmk (by positivity)
  have la : rad A α ≤ M * (C/(A.n:ℝ)^a) := by
    calc
      _ ≤ c * (K*C) / (A.n:ℝ)^a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left har he.le) (by positivity)
      _ = c*K * (C/(A.n:ℝ)^a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmk (by positivity)
  have lb : d ≤ M * b := hd.trans (mul_le_mul_of_nonneg_right hmb hb)
  exact (add_le_add (add_le_add lt la) lb).trans_eq (by unfold M c; ring)
end Scalar17
