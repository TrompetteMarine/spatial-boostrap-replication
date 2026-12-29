import Cells17

namespace Cells17

theorem expect_balance : ∀ (S : Finset ℝ) (hne : S.Nonempty) (b : ℝ → ℝ)
    (C A t H : ℝ), 0 < C → 0 ≤ A → 0 < t →
    (∀ s ∈ S, 0 < s ∧ s ≤ H/6) →
    let l := min C (S.inf' hne (fun s => max (b s) (t*s)))
    let R := l/t
    let r := min C (A + S.inf' hne (fun s => b s + t*s))
    0 < l ∧ r ≤ A + 2*l ∧ (∀ s ∈ S, s < R → l ≤ b s) ∧
    (H/6 < R → ∀ s ∈ S, l ≤ b s) := @balance

theorem expect_tracePenalty : ∀ {I : Type} (S : Finset I) (z : I → ℝ)
    (V F : ℝ), V ≤ F^2 → (∑ i ∈ S, (z i)^2) ≤ F^2 →
    2*V + (∑ i ∈ S, z i)^2 ≤ ((S.card:ℝ)+2)*F^2 := @tracePenalty

theorem expect_switchMean : ∀ (c l e v : ℝ), 0 < e → 0 ≤ c*l →
    e * (Real.sqrt (c*l/e))^2 * v = c*l*v := @switchMean

theorem expect_switchPower : ∀ (u e ν : ℝ), 0 ≤ u → 0 < e → 0 < ν →
    e * (u/e)^ν = (u * e^(-(1-1/ν)))^ν := @switchPower

theorem expect_rankPenalty : ∀ (m c₀ C H n l D a : ℝ),
    0 < m → 0 < c₀ → 0 < C → 0 < H → 0 < n → 0 < l → 1 ≤ D →
    let t := C * m^(-a) / Real.sqrt n
    D ≤ 4*H^2 / (l/t)^2 →
    l * (c₀/m)^(-a) * Real.sqrt (D+2) ≤ 4*C*c₀^(-a)*H/Real.sqrt n := @rankPenalty

theorem expect_switchedBound : ∀ (m c₀ C H n l D ν c L F U : ℝ),
    0 < m → 0 < c₀ → 0 < C → 0 < H → 0 < n → 0 < l → 1 ≤ D →
    1 < ν → 0 ≤ c → 0 ≤ F →
    let a := 1-1/ν
    let t := C * m^(-a) / Real.sqrt n
    let e := c₀/m
    D ≤ 4*H^2 / (l/t)^2 →
    8*c*c₀^(-a)*H ≤ L*Real.sqrt n →
    U ≤ (Real.sqrt (D+2)*F)^ν →
    (2:ℝ)^ν * e * (c*l/e)^ν * U ≤ (L*C*F)^ν := @switchedBound

theorem expect_logLoss : ∀ x : ℝ, 0 ≤ x →
    (2*x - Real.log (1+2*x))/2 ≤ x^2 := @logLoss

theorem expect_gaussianCost : ∀ (m C H n l D c : ℝ),
    0 < m → 0 < C → 0 < n → 0 < l → 0 ≤ D → 0 ≤ c →
    let t := C / Real.sqrt m / Real.sqrt n
    let x := c*l/C
    D ≤ 4*H^2 / (l/t)^2 →
    m*D*((2*x - Real.log (1+2*x))/2) ≤ 4*c^2*H^2/n := @gaussianCost

#print axioms balance
#print axioms tracePenalty
#print axioms switchMean
#print axioms switchPower
#print axioms rankPenalty
#print axioms switchedBound
#print axioms logLoss
#print axioms gaussianCost
end Cells17
