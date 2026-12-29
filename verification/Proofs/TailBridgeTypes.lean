import TailBridge
open MeasureTheory ProbabilityTheory Set
namespace TailBridge

theorem expect_uniformHinge : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ℝ) (θ : ℝ) (_hθ : 0 < θ)
    (_hm : Measurable A) (_hn : ∀ ω, 0 ≤ A ω),
    (μ.prod (volume.restrict (Ioo (0:ℝ) 1))).real
      {z | θ * A z.1 / z.2 < θ} = ∫ ω, max (1 - A ω) 0 ∂μ := @uniformHinge

theorem expect_segment : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l u : Ω → ℝ) (a b c : ℝ) (_hab : a ≤ b)
    (_hl : Measurable l) (_hu : Measurable u)
    (_hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (_hc : ∀ t ∈ Ioc a b, c ≤ μ.real {ω | l ω ≤ t ∧ t ≤ u ω}),
    (b-a)*c ≤ ∫ ω, max (u ω - l ω) 0 ∂μ := @segment

theorem expect_coupledSegment : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l u : Ω → ℝ) (a b α η : ℝ) (_hab : a ≤ b)
    (_hl : Measurable l) (_hu : Measurable u)
    (_hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (_hc : ∀ t ∈ Ioc a b, ∃ l' u' : Ω → ℝ,
      1-α ≤ μ.real {ω | l' ω ≤ t ∧ t ≤ u' ω} ∧
      μ.real {ω | l ω ≠ l' ω ∨ u ω ≠ u' ω} ≤ η),
    (b-a)*(1-α-η) ≤ ∫ ω, max (u ω - l ω) 0 ∂μ := @coupledSegment

theorem expect_strictUpper : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {j : ℕ} (X : Fin j → Ω → ℝ) (A : Ω → ℝ) (p m α θ : ℝ)
    (_hp : 1 < p) (_ha : 0 < α) (_hs : (1-m)^j < α) (_hθ : 0 < θ)
    (_hind : iIndepFun X μ) (_hm : ∀ i, Measurable (X i)) (_hx : ∀ i ω, 0 ≤ X i ω)
    (_hi : ∀ i, Integrable (X i) μ) (_hip : ∀ i, Integrable (fun ω => X i ω ^ p) μ)
    (_he : ∀ i, (∫ ω, X i ω ∂μ) = m) (_hu : ∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ m)
    (_hA : ∀ ω, p/(p-1) * (∑ i, X i ω) ≤ A ω) (_hAi : Integrable A μ),
    Integrable (fun ω => θ * A ω / (1-(1-m)^j/α)) μ ∧
    μ.real {ω | θ * A ω / (1-(1-m)^j/α) < θ} ≤ α := @strictUpper

theorem expect_randomizedUpper : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {j : ℕ} (X : Fin j → Ω → ℝ) (A : Ω → ℝ) (p m θ : ℝ)
    (_hp : 1 < p) (_hθ : 0 < θ)
    (_hind : iIndepFun X μ) (_hm : ∀ i, Measurable (X i)) (_hx : ∀ i ω, 0 ≤ X i ω)
    (_hi : ∀ i, Integrable (X i) μ) (_hip : ∀ i, Integrable (fun ω => X i ω ^ p) μ)
    (_he : ∀ i, (∫ ω, X i ω ∂μ) = m) (_hu : ∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ m)
    (_hA : ∀ ω, p/(p-1) * (∑ i, X i ω) ≤ A ω) (_hAm : Measurable A),
    (μ.prod (volume.restrict (Ioo (0:ℝ) 1))).real
      {z | θ * A z.1 / z.2 < θ} ≤ (1-m)^j := @randomizedUpper

theorem expect_trialsProbability : ∀ (j : ℕ), IsProbabilityMeasure (trials j) := @trialsProbability

theorem expect_allLow : ∀ (j : ℕ) (r : ℝ) (_hr : 0 < r) (_hr' : r < 1),
    (trials j).real (Set.pi univ (fun _ => Ioo 0 r)) = r^j := @allLow

theorem expect_impossible : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l u : Ω → ℝ) (j : ℕ) (m α : ℝ)
    (_hm : 0 < m) (_hm' : m < 1) (_hj : 0 < j) (_ha : α ≤ (1-m)^j)
    (_hl : Measurable l) (_hu : Measurable u)
    (_honest : ∀ t : ℝ, 1 < t → ∃ l' u' : (Fin j → ℝ) × Ω → ℝ,
      ((trials j).prod μ).real {z | ¬ (l' z ≤ t ∧ t ≤ u' z)} ≤ α ∧
      ∀ v ∈ Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t))), ∀ ω,
        l' (v,ω) = l ω ∧ u' (v,ω) = u ω),
    ¬ Integrable (fun ω => max (u ω - l ω) 0) μ := @impossible

theorem expect_rareDrawLower : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l u : Ω → ℝ) (h : ℕ) (e M α : ℝ)
    (_he : 0 < e) (_he' : e < 1) (_hM : 0 < M)
    (_hl : Measurable l) (_hu : Measurable u)
    (_hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (_hc : ∀ v ∈ Ioc (0:ℝ) 1, ∃ (l' u' : Ω → ℝ) (D : Fin h → Set Ω),
      1-α ≤ μ.real {ω | l' ω ≤ 1-e+v*(e*M) ∧ 1-e+v*(e*M) ≤ u' ω} ∧
      (∀ i, μ.real (D i) ≤ e) ∧
      (∀ ω, (∀ i, ω ∉ D i) → l ω = l' ω ∧ u ω = u' ω)),
    (e*M)*(1-α-h*e)/(1-e) ≤ (∫ ω, max (u ω - l ω) 0 ∂μ)/(1-e) := @rareDrawLower

theorem expect_precisionUpper : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (p α θ r : ℝ) (_hp : 0 < p) (_hθ : 0 < θ)
    (_hr : 0 < r) (_hr' : r < 1) (_hn : ∀ ω, 0 ≤ Y ω)
    (_hi : Integrable Y μ) (_he : (∫ ω, Y ω ∂μ) = θ)
    (_hip : Integrable (fun ω => |Y ω/θ-1|^p) μ)
    (_hm : (∫ ω, |Y ω/θ-1|^p ∂μ) ≤ r^p*α),
    μ.real {ω | ¬ (Y ω/(1+r) ≤ θ ∧ θ ≤ Y ω/(1-r))} ≤ α ∧
    (∫ ω, max (Y ω/(1-r) - Y ω/(1+r)) 0 ∂μ)/θ = 2*r/(1-r^2) := @precisionUpper

#print axioms uniformHinge
#print axioms segment
#print axioms coupledSegment
#print axioms strictUpper
#print axioms randomizedUpper
#print axioms trialsProbability
#print axioms allLow
#print axioms impossible
#print axioms rareDrawLower
#print axioms precisionUpper
end TailBridge
