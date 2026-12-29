import Strict17
open MeasureTheory Set TailBridge
namespace Strict17

theorem expect_support : ∀ (B M p ν : ℝ), 1 < B → 1 < M → 1/B ≤ p → p ≤ 1 → 1 < ν →
    let t := 1+p*(M-1)
    M ≤ B*t ∧ (1-p)+p*M^ν ≤ B^(ν-1)*t^ν := @support
#print axioms support

theorem expect_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l u : Ω → ℝ) (k : ℕ) (B M ν α ε : ℝ) :
    1 < B → 1 < M → 1 < ν → 0 < ε → ε < 1-1/B → α < (1-1/B-ε)^k →
    Measurable l → Measurable u → Integrable (fun ω => max (u ω - l ω) 0) μ →
    (∀ p ∈ Ioc (1/B) (1/B+ε),
      (1-p)+p*M^ν ≤ B^(ν-1)*(1+p*(M-1))^ν →
      ∃ (L U : (Fin k → ℝ) × Ω → ℝ),
        ((trials k).prod μ).real {z | ¬ (L z ≤ 1+p*(M-1) ∧ 1+p*(M-1) ≤ U z)} ≤ α ∧
        ∀ x ∈ Set.pi univ (fun _ : Fin k => Ioo 0 (1-p)), ∀ ω,
          L (x,ω) = l ω ∧ U (x,ω) = u ω) →
    0 < 1-α/(1-1/B-ε)^k ∧
    ε*(M-1)*(1-α/(1-1/B-ε)^k) ≤ ∫ ω, max (u ω-l ω) 0 ∂μ :=
  bound μ l u k B M ν α ε
#print axioms bound
end Strict17
