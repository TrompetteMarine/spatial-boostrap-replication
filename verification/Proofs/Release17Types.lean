import Release17
open MeasureTheory Set TailBridge FieldBridge
namespace Release17
variable {E I Ω : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]

theorem expect_actual (ρ : Measure Ω) [IsProbabilityMeasure ρ] (k n : ℕ)
    (g : E →ₗ[ℝ] ℝ) (Q : I → E → ℝ) (u v : E)
    (B M ν α ε : ℝ) (L R : Release I k n → Ω → ℝ) :
    g u = 1 → (g v)^2 = M → (∀ i, Q i u = Q i v) →
    1 < B → 1 < M → 1 < ν → 0 < ε → ε < 1-1/B → α < (1-1/B-ε)^k →
    let base := release g Q Finset.univ (fun _ : Fin k => u) (fun _ : Fin n => u)
    let μ := (trials n).prod ρ
    let loss := fun z : (Fin n → ℝ) × Ω => max (R base z.2 - L base z.2) 0
    Measurable (L base) → Measurable (R base) → Integrable loss μ →
    (∀ p ∈ Ioc (1/B) (1/B+ε),
      (1-p)*(g u)^2 + p*(g v)^2 = 1+p*(M-1) →
      (1-p)*((g u)^2)^ν + p*((g v)^2)^ν ≤ B^(ν-1)*(1+p*(M-1))^ν →
      ((trials k).prod μ).real {z |
        let d := release g Q Finset.univ
          (fun i => if z.1 i ∈ Ioo 0 (1-p) then u else v)
          (fun i => if z.2.1 i ∈ Ioo 0 (1-p) then u else v)
        ¬ (L d z.2.2 ≤ 1+p*(M-1) ∧ 1+p*(M-1) ≤ R d z.2.2)} ≤ α) →
    0 < 1-α/(1-1/B-ε)^k ∧ ε*(M-1)*(1-α/(1-1/B-ε)^k) ≤ ∫ z, loss z ∂μ :=
  actual ρ k n g Q u v B M ν α ε L R
#print axioms actual
end Release17
