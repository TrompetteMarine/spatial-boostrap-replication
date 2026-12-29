import ArchiveChoice
open MeasureTheory AuditBridge
namespace ArchiveChoice

/-- Select the action and all radii before the probability space and law.
The scale set, sample counts, known moments and bias ceilings are fixed. -/
theorem expect_upper :
    ∀ (S : Finset ℝ) (hne : S.Nonempty) (ν α C K n : ℝ)
      (mT mA : ℕ) (b d : ℝ → ℝ),
    1 < ν → ν ≤ 2 → 0 < α → α ≤ 1 → 0 < C → 0 < K → 0 < n →
    0 < mT → 0 < mA →
    (∀ s ∈ S, 0 < s ∧ 0 ≤ b s ∧ 0 ≤ d s ∧ d s ≤ 36/11*b s) →
    let a := 1 - 1/ν
    let v := fun s => b s + C*s/Real.sqrt n/(mT:ℝ)^a
    let raw := C/(mA:ℝ)^a + S.inf' hne v
    let r := min C raw
    let M := max ((6/α)^(1/ν)*K) (36/11)
    ∃ s ∈ S, v s = S.inf' hne v ∧
    let R := (6/α)^(1/ν)*(K*C*s/Real.sqrt n)/(mT:ℝ)^a +
             (6/α)^(1/ν)*(K*C)/(mA:ℝ)^a + d s
    let E := fun z : ℝ × ℝ => if C ≤ raw then 0 else z.1 + z.2
    let L := fun z : ℝ × ℝ => if C ≤ raw then 0 else E z - R
    let U := fun z : ℝ × ℝ => if C ≤ raw then C else E z + R
    Measurable E ∧ Measurable L ∧ Measurable U ∧
    (∀ z, L z ≤ U z ∧ U z - L z ≤ 2*M*r) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T A : Sample μ ν) (θ : ℝ),
      0 ≤ θ → θ ≤ C → T.n = mT → A.n = mA →
      T.K ≤ K*C*s/Real.sqrt n → A.K ≤ K*C → |T.a + A.a - θ| ≤ d s →
      let X := fun ω => (avg T ω, avg A ω)
      let loss := fun ω => |E (X ω) - θ|
      let len := fun ω => U (X ω) - L (X ω)
      Measurable X ∧ Integrable loss μ ∧ (∫ ω, loss ω ∂μ) ≤ M*r ∧
      μ.real {ω | θ < L (X ω) ∨ U (X ω) < θ} ≤ α ∧
      Integrable len μ ∧ (∫ ω, len ω ∂μ) ≤ 2*M*r := @upper
#print axioms upper

end ArchiveChoice
