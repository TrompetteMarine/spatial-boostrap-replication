import PrecisionBridge
open MeasureTheory ProbabilityTheory Finset
namespace PrecisionBridge

theorem expect_radiusIdentity : ∀ (h : ℕ) (p B α : ℝ) (_hh : 0 < h)
    (_hp : 1 < p) (_hB : 1 < B) (_ha : 0 < α),
    0 < radius h p B α ∧
    2*(1+B^(p-1))/(h:ℝ)^(p-1) = (radius h p B α)^p*α := @radiusIdentity

theorem expect_rateBound : ∀ (h : ℕ) (p B α : ℝ) (_hh : 0 < h)
    (_hp : 1 < p) (_hB : 1 < B) (_ha : 0 < α) (_hr : radius h p B α ≤ 1/2),
    2*radius h p B α/(1-(radius h p B α)^2) ≤
      (8/3)*(2*(1+B^(p-1))/α)^(1/p)/(h:ℝ)^(1-1/p) := @rateBound

theorem expect_precision : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : ℕ} (W : Fin h → Ω → ℝ) (p B θ α : ℝ)
    (_hh : 0 < h) (_hp : 1 < p) (_hp2 : p ≤ 2) (_hB : 1 < B) (_ht : 0 < θ)
    (_ha : 0 < α) (_hr : radius h p B α < 1)
    (_hm : ∀ i, Measurable (W i)) (_hind : iIndepFun W μ)
    (_hn : ∀ i ω, 0 ≤ W i ω) (_hi : ∀ i, Integrable (W i) μ)
    (_he : ∀ i, (∫ ω, W i ω ∂μ) = θ)
    (_hv : ∀ i, Integrable (fun ω => W i ω ^ p) μ)
    (_hb : ∀ i, (∫ ω, W i ω ^ p ∂μ) ≤ B^(p-1)*θ^p),
    let r := radius h p B α
    μ.real {ω | ¬ (avg W ω/(1+r) ≤ θ ∧ θ ≤ avg W ω/(1-r))} ≤ α ∧
    (∫ ω, max (avg W ω/(1-r) - avg W ω/(1+r)) 0 ∂μ)/θ = 2*r/(1-r^2) := @precision

theorem expect_observableUpper : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {j : ℕ} (W : Fin j → Ω → ℝ) (S : Ω → ℝ) (p B θ : ℝ)
    (_hp : 1 < p) (_hB : 1 < B) (_ht : 0 < θ)
    (_hm : ∀ i, Measurable (W i)) (_hind : iIndepFun W μ)
    (_hn : ∀ i ω, 0 ≤ W i ω) (_hi : ∀ i, Integrable (W i) μ)
    (_he : ∀ i, (∫ ω, W i ω ∂μ) = θ)
    (_hv : ∀ i, Integrable (fun ω => W i ω ^ p) μ)
    (_hb : ∀ i, (∫ ω, W i ω ^ p ∂μ) ≤ B^(p-1)*θ^p)
    (_hSm : Measurable S) (_hSi : Integrable S μ) (_hS : ∀ ω, (∑ i, W i ω) ≤ S ω),
    let d := p/(p-1)
    let q := 1-1/B
    (∀ α : ℝ, 0 < α → q^j < α →
      Integrable (fun ω => d*S ω/(B*(1-q^j/α))) μ ∧
      μ.real {ω | d*S ω/(B*(1-q^j/α)) < θ} ≤ α) ∧
    (μ.prod (volume.restrict (Set.Ioo (0:ℝ) 1))).real
      {z | d*S z.1/(B*z.2) < θ} ≤ q^j := @observableUpper

#print axioms radiusIdentity
#print axioms rateBound
#print axioms precision
#print axioms observableUpper
end PrecisionBridge
