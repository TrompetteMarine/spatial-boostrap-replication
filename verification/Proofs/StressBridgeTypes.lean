import StressBridge
open MeasureTheory Set TailBridge
namespace StressBridge

theorem expect_curve (a w R : ℝ) (ha : a ≤ 1/4) (hw : 0 ≤ w) (hR : w ≤ R) :
    let x := Real.sqrt (w/2) + Real.sqrt ((1/2-a)*(R-w))
    let y := Real.sqrt (w/2) - Real.sqrt ((1/2-a)*(R-w))
    (x+y)^2/2 = w ∧ Domination.twoQ a x y = (1/2-a)*R := curve a w R ha hw hR
#print axioms curve

theorem expect_zeroCase (p B S r A q α : ℝ) (j : ℕ)
    (hp : 1 < p) (hB : 1 < B) (hS : 0 ≤ S) (_hr : 0 ≤ r) (_hr' : r < 1)
    (ha : 0 < α) (hq : q^j < α) (hA : A = 0) :
    0 ≤ p/(p-1)*S/(B*(1-q^j/α)) ∧
    (∀ v : ℝ, 0 < v → 0 ≤ p/(p-1)*S/(B*v)) ∧
    A/(1+r) = 0 ∧ A/(1-r) = 0 := zeroCase p B S r A q α j hp hB hS _hr _hr' ha hq hA
#print axioms zeroCase

theorem expect_bounded {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (m T : ℝ) (ht : 1 ≤ T)
    (hl : Measurable l) (hu : Measurable u)
    (h : ∀ t : ℝ, 1 < t → t ≤ T → m/t ≤ μ.real {ω | l ω ≤ t ∧ t ≤ u ω}) :
    Integrable (fun ω => max (u ω - l ω) 0) μ →
    m * Real.log T ≤ ∫ ω, max (u ω - l ω) 0 ∂μ := bounded μ l u m T ht hl hu h
#print axioms bounded

theorem expect_logarithmic {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (j : ℕ) (m α p T : ℝ) (hp : 1 < p) (hT : 1 ≤ T)
    (L U : ℝ → Ω → ℝ)
    (hm : 0 < m) (hm' : m < 1) (hj : 0 < j) (ha : α ≤ (1-m)^j)
    (hl : Measurable (L j)) (hu : Measurable (U j))
    (honest : ∀ t : ℝ, 1 < t → t ≤ T →
      (∫ x, FieldBridge.W m t x ∂FieldBridge.U) = t →
      (∫ x, FieldBridge.W m t x ^ p ∂FieldBridge.U) ≤ (1/m)^(p-1)*t^p →
      ((trials j).prod μ).real
        {z | ¬ (L (∑ i, FieldBridge.W m t (z.1 i)) z.2 ≤ t ∧
               t ≤ U (∑ i, FieldBridge.W m t (z.1 i)) z.2)} ≤ α)
    (hi : Integrable (fun ω => max (U j ω - L j ω) 0) μ) :
    m * Real.log T ≤ ∫ ω, max (U j ω - L j ω) 0 ∂μ := logarithmic μ j m α p T hp hT L U hm hm' hj ha hl hu honest hi
#print axioms logarithmic
end StressBridge
