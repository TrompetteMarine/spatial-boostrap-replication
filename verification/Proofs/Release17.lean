import Strict17
import FieldBridge
open MeasureTheory Set TailBridge FieldBridge
namespace Release17
variable {E I Ω : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]
/-- The strict lower bound for all the measurements and a single aggregate.
Since the observation is even in each field, use the selectors only.
The n unaudited uniforms at the baseline are independent dummy variables. -/
theorem actual (ρ : Measure Ω) [IsProbabilityMeasure ρ] (k n : ℕ)
    (g : E →ₗ[ℝ] ℝ) (Q : I → E → ℝ) (u v : E)
    (B M ν α ε : ℝ) (L R : Release I k n → Ω → ℝ)
    (hu : g u = 1) (hv : (g v)^2 = M) (hq : ∀ i, Q i u = Q i v)
    (hb : 1 < B) (hm : 1 < M) (hν : 1 < ν) (he : 0 < ε)
    (he' : ε < 1-1/B) (ha : α < (1-1/B-ε)^k) :
    let b := release g Q Finset.univ (fun _ : Fin k => u) (fun _ : Fin n => u)
    let μ := (trials n).prod ρ
    let loss := fun z : (Fin n → ℝ) × Ω => max (R b z.2 - L b z.2) 0
    Measurable (L b) → Measurable (R b) → Integrable loss μ →
    (∀ p ∈ Ioc (1/B) (1/B+ε),
      (1-p)*(g u)^2 + p*(g v)^2 = 1+p*(M-1) →
      (1-p)*((g u)^2)^ν + p*((g v)^2)^ν ≤ B^(ν-1)*(1+p*(M-1))^ν →
      ((trials k).prod μ).real {z |
        let d := release g Q Finset.univ
          (fun i => if z.1 i ∈ Ioo 0 (1-p) then u else v)
          (fun i => if z.2.1 i ∈ Ioo 0 (1-p) then u else v)
        ¬ (L d z.2.2 ≤ 1+p*(M-1) ∧ 1+p*(M-1) ≤ R d z.2.2)} ≤ α) →
    0 < 1-α/(1-1/B-ε)^k ∧ ε*(M-1)*(1-α/(1-1/B-ε)^k) ≤ ∫ z, loss z ∂μ := by
  intro b μ loss hl hr hi hon
  refine Strict17.bound μ (L b ∘ Prod.snd) (R b ∘ Prod.snd) k B M ν α ε
    hb hm hν he he' ha (hl.comp measurable_snd) (hr.comp measurable_snd) hi ?_
  intro p hp hmoment
  let d := fun z : (Fin k → ℝ) × (Fin n → ℝ) × Ω => release g Q Finset.univ
    (fun i => if z.1 i ∈ Ioo 0 (1-p) then u else v)
    (fun i => if z.2.1 i ∈ Ioo 0 (1-p) then u else v)
  have hc := hon p hp (by rw [hu,hv]; ring) (by simpa only [hu,hv,one_pow,Real.one_rpow,mul_one] using hmoment)
  refine ⟨fun z => L (d z) z.2.2, fun z => R (d z) z.2.2, hc, ?_⟩
  intro x hx y
  have h : d (x,y) = b := by
    have low (i : Fin k) : x i ∈ Ioo 0 (1-p) := hx i (mem_univ i)
    simp only [d,b,release,low,if_true,Prod.mk.injEq,true_and]
    funext j i
    split <;> first | rfl | exact (hq i).symm
  dsimp only [Function.comp_apply]
  rw [h]
  exact ⟨rfl,rfl⟩
end Release17
