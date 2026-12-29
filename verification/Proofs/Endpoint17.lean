import Audit17
open MeasureTheory Set TailBridge FieldBridge
namespace Endpoint17
/-- m = 1/B. An upper endpoint in the actual all-low, signed-ray experiment
may be infinite. Honesty over the finite two-point family forces mass at +∞. -/
theorem mass {E β Ω : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] {j n : ℕ}
    (g : E →ₗ[ℝ] ℝ) (Q : β → E → ℝ) (v : E) (A : Finset (Fin j))
    (m p α : ℝ) (V : Release β j n → Ω → EReal)
    (hg : g v = 1) (hQ : ∀ b (c : ℝ), Q b (c • v) = c^2 * Q b v)
    (hn : n = 0 ∨ ∀ b, Q b v = 0) (hm : 0 < m) (hm' : m < 1) (hp : 1 < p)
    (hset : MeasurableSet {ω | V (baseline Q v A) ω = ⊤})
    (honest : ∀ t : ℝ, 1 < t →
      Integrable (amp m t) (U.prod U) → (∫ x, amp m t x ∂(U.prod U)) = 0 →
      Integrable (fun x => amp m t x ^ 2) (U.prod U) →
      (∫ x, amp m t x ^ 2 ∂(U.prod U)) = t →
      Integrable (fun x => (amp m t x ^ 2)^p) (U.prod U) →
      (∫ x, (amp m t x ^ 2)^p ∂(U.prod U)) ≤ (1/m)^(p-1)*t^p →
      ((trials j).prod (auxiliary j n ρ)).real
        {z | V (data g Q v A m t z) z.2.2.2.2 < (t:EReal)} ≤ α) :
    1-α/(1-m)^j ≤ ρ.real {ω | V (baseline Q v A) ω = ⊤} := by
  let base : Release β j n := baseline Q v A
  let seed : Aux j n Ω → Ω := fun z => z.2.2.2
  have hs : MeasurePreserving seed (auxiliary j n ρ) ρ := by
    have h1 : MeasurePreserving Prod.snd (auxiliary j n ρ)
        ((trials j).prod ((trials n).prod ρ)) :=
      ⟨measurable_snd, by simp [auxiliary]⟩
    have h2 : MeasurePreserving Prod.snd ((trials j).prod ((trials n).prod ρ))
        ((trials n).prod ρ) := ⟨measurable_snd, by simp⟩
    have h3 : MeasurePreserving Prod.snd ((trials n).prod ρ) ρ := ⟨measurable_snd, by simp⟩
    exact h3.comp (h2.comp h1)
  have he : ρ.real {ω | V (baseline Q v A) ω = ⊤} =
      (auxiliary j n ρ).real {ω | V base (seed ω) = ⊤} := by
    exact congrArg ENNReal.toReal (hs.measure_preimage hset.nullMeasurableSet).symm
  rw [he]
  refine Audit17.infiniteMass (auxiliary j n ρ) (V base ∘ seed) 1 _ 0 ?_
  intro r _ _ t ht
  rw [pow_zero, one_mul]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := admissible m t p hm hm' ht hp
  have hc := honest t ht h1 h2 h3 h4 h5 h6
  let L := Set.pi univ (fun _ : Fin j => Ioo 0 ((1-m)/(1-m/t)))
  let C := {ω | V base (seed ω) < (t:EReal)}
  have sub : L ×ˢ C ⊆ {z | V (data g Q v A m t z) z.2.2.2.2 < (t:EReal)} := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    have hd : data g Q v A m t (x,z) = base :=
      sameRelease g Q v A hg hQ hn m t hm ht z.2.1 x z.2.2.1 z.1 hx
    change V (data g Q v A m t (x,z)) (seed z) < (t:EReal)
    rw [hd]
    exact hz
  obtain ⟨hr,hr',_⟩ := HtBoundary.twoPoint m t 2 hm hm' ht one_lt_two
  have hL : (trials j).real L = ((1-m)/(1-m/t))^j := allLow j _ hr hr'
  have h := (measureReal_mono sub (measure_ne_top ((trials j).prod (auxiliary j n ρ)) _)).trans hc
  rw [measureReal_prod_prod,hL] at h
  have hq : 0 < 1-m := sub_pos.mpr hm'
  have hd : 0 < 1-m/t := sub_pos.mpr ((div_lt_one (by linarith)).mpr (lt_trans hm' ht))
  have hl : 1-m ≤ (1-m)/(1-m/t) := by
    apply (le_div_iff₀ hd).mpr
    exact mul_le_of_le_one_right hq.le (sub_le_self _ (div_nonneg hm.le (by linarith)))
  apply (le_div_iff₀ (pow_pos hq j)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hl j) measureReal_nonneg).trans h
end Endpoint17
