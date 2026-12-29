import LowerBridge
open MeasureTheory Set
namespace LowerBridge

theorem expect_budget : ∀ (p B e : ℝ) (_hp : 1 < p) (_hB : 1 < B) (_he : 0 < e),
    0 < height p B e ∧ e * (height p B e)^p = gap p B := @budget

theorem expect_admissible : ∀ (p B e v : ℝ) (_hp : 1 < p) (_hB : 1 < B) (_he : 0 < e)
    (_he' : e < 1) (_hv : v ∈ Icc (0:ℝ) 1) (_hs : B^(p-1)*p*e ≤ gap p B),
    let M := height p B e
    0 < 1-e+v*(e*M) ∧
    1-e+e*v*M^p ≤ B^(p-1)*(1-e+v*(e*M))^p := @admissible

theorem expect_scale : ∀ (h : ℕ) (p B α : ℝ) (_hh : 0 < h) (_hp : 1 < p) (_hB : 1 < B)
    (_ha : α < 1),
    freq h α * height p B (freq h α) =
      (gap p B)^(1/p)*((1-α)/2)^(1-1/p)/(h:ℝ)^(1-1/p) := @scale

theorem expect_lowerRate : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (h : ℕ) (p B α : ℝ)
    (_hh : 0 < h) (_hp : 1 < p) (_hB : 1 < B) (_ha : 0 < α) (_ha' : α < 1)
    (_hs : B^(p-1)*p*freq h α ≤ gap p B)
    (_hl : Measurable l) (_hu : Measurable u)
    (_hi : Integrable (fun ω => max (u ω - l ω) 0) μ)
    (_hc : let e := freq h α
          let M := height p B e
          ∀ v ∈ Ioc (0:ℝ) 1, 0 < 1-e+v*(e*M) →
            1-e+e*v*M^p ≤ B^(p-1)*(1-e+v*(e*M))^p →
            ∃ (l' u' : Ω → ℝ) (D : Fin h → Set Ω),
              1-α ≤ μ.real {ω | l' ω ≤ 1-e+v*(e*M) ∧ 1-e+v*(e*M) ≤ u' ω} ∧
              (∀ i, μ.real (D i) ≤ e) ∧
              (∀ ω, (∀ i, ω ∉ D i) → l ω = l' ω ∧ u ω = u' ω)),
    ((1-α)/2 * (gap p B)^(1/p)*((1-α)/2)^(1-1/p))/(h:ℝ)^(1-1/p) ≤
      (∫ ω, max (u ω - l ω) 0 ∂μ)/(1-freq h α) := @lowerRate

#print axioms budget
#print axioms admissible
#print axioms scale
#print axioms lowerRate
end LowerBridge
