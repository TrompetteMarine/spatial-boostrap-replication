import MeanBridge
open Finset MeasureTheory ProbabilityTheory
namespace MeanBridge

theorem expect_tangent : ∀ (x y p : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_hp : 1 < p),
    p*x^(p-1)*y ≤ (p-1)*x^p + y^p := @tangent

theorem expect_remainderNonneg : ∀ (x y p : ℝ) (_hx : 0 ≤ x) (_hp : 1 < p) (_h2 : p ≤ 2),
    |x+y|^p ≤ x^p + p*x^(p-1)*y + 2*|y|^p := @remainderNonneg

theorem expect_remainder : ∀ (x y p : ℝ) (_hp : 1 < p) (_h2 : p ≤ 2),
    |x+y|^p ≤ |x|^p + slope p x * y + 2*|y|^p := @remainder

theorem expect_slopeBound : ∀ (x y p : ℝ) (_hp : 1 < p),
    |slope p x * y| ≤ (p-1)*|x|^p + |y|^p := @slopeBound

theorem expect_step : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (p : ℝ) (_hp : 1 < p) (_h2 : p ≤ 2)
    (_hx : Measurable X) (_hy : Measurable Y) (_hi : IndepFun X Y μ)
    (_he : (∫ ω, Y ω ∂μ) = 0)
    (_hxp : Integrable (fun ω => |X ω|^p) μ)
    (_hyp : Integrable (fun ω => |Y ω|^p) μ),
    Integrable (fun ω => |X ω+Y ω|^p) μ ∧
    (∫ ω, |X ω+Y ω|^p ∂μ) ≤ (∫ ω, |X ω|^p ∂μ) + 2 * ∫ ω, |Y ω|^p ∂μ := @step

theorem expect_vonBahrEsseen : ∀ {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset I) (X : I → Ω → ℝ) (p : ℝ) (_hp : 1 < p) (_h2 : p ≤ 2)
    (_hm : ∀ i, Measurable (X i)) (_hi : iIndepFun X μ)
    (_he : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (_hv : ∀ i, Integrable (fun ω => |X i ω|^p) μ),
    Integrable (fun ω => |∑ i ∈ s, X i ω|^p) μ ∧
    (∫ ω, |∑ i ∈ s, X i ω|^p ∂μ) ≤ 2 * ∑ i ∈ s, ∫ ω, |X i ω|^p ∂μ := @vonBahrEsseen

theorem expect_average : ∀ {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset I) (X : I → Ω → ℝ) (p M : ℝ) (_hp : 1 < p) (_h2 : p ≤ 2)
    (_hs : 0 < s.card) (_hm : ∀ i, Measurable (X i)) (_hi : iIndepFun X μ)
    (_he : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (_hv : ∀ i, Integrable (fun ω => |X i ω|^p) μ)
    (_hb : ∀ i, (∫ ω, |X i ω|^p ∂μ) ≤ M),
    Integrable (fun ω => |(∑ i ∈ s, X i ω) / s.card|^p) μ ∧
    (∫ ω, |(∑ i ∈ s, X i ω) / s.card|^p ∂μ) ≤ 2*M/(s.card:ℝ)^(p-1) := @average

theorem expect_radius : ∀ {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset I) (X : I → Ω → ℝ)
    (p K η : ℝ) (_hp : 1 < p) (_h2 : p ≤ 2) (_hk : 0 < K) (_hη : 0 < η)
    (_hs : 0 < s.card) (_hm : ∀ i, Measurable (X i)) (_hi : iIndepFun X μ)
    (_he : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (_hv : ∀ i, Integrable (fun ω => |X i ω|^p) μ)
    (_hb : ∀ i, (∫ ω, |X i ω|^p ∂μ) ≤ K^p),
    μ.real {ω | (2/η)^(1/p)*K/(s.card:ℝ)^(1-1/p) < |(∑ i ∈ s, X i ω)/s.card|} ≤ η := @radius

theorem expect_normalized : ∀ {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset I) (Z : I → Ω → ℝ)
    (p M : ℝ) (_hp : 1 < p) (_h2 : p ≤ 2) (_hs : 0 < s.card)
    (_hm : ∀ i, Measurable (Z i)) (_hi : iIndepFun Z μ)
    (_hn : ∀ i ω, 0 ≤ Z i ω) (_hint : ∀ i, Integrable (Z i) μ)
    (_he : ∀ i, (∫ ω, Z i ω ∂μ) = 1)
    (_hv : ∀ i, Integrable (fun ω => (Z i ω)^p) μ)
    (_hb : ∀ i, (∫ ω, (Z i ω)^p ∂μ) ≤ M),
    Integrable (fun ω => |(∑ i ∈ s, Z i ω) / s.card - 1|^p) μ ∧
    (∫ ω, |(∑ i ∈ s, Z i ω) / s.card - 1|^p ∂μ) ≤
      2*(1+M)/(s.card:ℝ)^(p-1) := @normalized

theorem expect_block : ∀ {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset I) (X : I → Ω → ℝ)
    (p K m d t : ℝ) (_hp : 1 < p) (_h2 : p ≤ 2) (_hk : 0 < K)
    (_hm0 : 0 < m) (_hd : 0 < d) (_ht : 0 < t)
    (_hs : 0 < s.card) (_hg : m ≤ 2*d*s.card)
    (_hm : ∀ i, Measurable (X i)) (_hi : iIndepFun X μ)
    (_he : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (_hv : ∀ i, Integrable (fun ω => |X i ω|^p) μ)
    (_hb : ∀ i, (∫ ω, |X i ω|^p ∂μ) ≤ K^p),
    μ.real {ω | t * (K * (d/m)^(1-1/p)) < |(∑ i ∈ s, X i ω)/s.card|} ≤ 4/t^p := @block

#print axioms tangent
#print axioms remainderNonneg
#print axioms remainder
#print axioms slopeBound
#print axioms step
#print axioms vonBahrEsseen
#print axioms average
#print axioms radius
#print axioms normalized
#print axioms block
end MeanBridge
