import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory
namespace SensorCover

theorem cross (l u p q a b : ℝ) (hl : l ≤ a) (hu : a ≤ u) (hp : p ≤ b) (hq : b ≤ q) :
    l-q ≤ a-b ∧ a-b ≤ u-p := ⟨sub_le_sub hl hq, sub_le_sub hu hp⟩

theorem triple (a b c l u p q r s D : ℝ) (hd : 0 < D)
    (hl : l ≤ a) (hu : a ≤ u) (hp : p ≤ b) (hq : b ≤ q) (hr : r ≤ c) (hs : c ≤ s) :
    (l/2-4*q+9*r/2)/D ≤ (a/2-4*b+9*c/2)/D ∧
    (a/2-4*b+9*c/2)/D ≤ (u/2-4*p+9*s/2)/D := by
  constructor <;> exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem joint (w t e L U a b d v : ℝ)
    (hl : L ≤ t) (hu : t ≤ U) (ha : a ≤ e) (hb : e ≤ b)
    (he : |w-t-e| ≤ d) (hv : |w-t| ≤ v) (hw : 0 ≤ w) :
    max 0 (max (L+a-d) (L-v)) ≤ w ∧ w ≤ min (U+b+d) (U+v) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  exact ⟨max_le hw (max_le (by linarith) (by linarith)), le_min (by linarith) (by linarith)⟩

theorem sensitivity (w l u d : ℝ) (hd : 0 ≤ d) :
    max 0 (max (l-w) (w-u)) ≤ d ↔ l-d ≤ w ∧ w ≤ u+d := by
  rw [max_le_iff, max_le_iff, and_iff_right hd]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem radius (a t w v x r s d : ℝ) (ha : |a-v| ≤ r) (ht : |x-t| ≤ s)
    (hd : |w-t-v| ≤ d) : |a+x-w| ≤ r+s+d := by
  obtain ⟨u,v'⟩ := abs_le.mp ha
  obtain ⟨z,b⟩ := abs_le.mp ht
  obtain ⟨f,g⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem coverage {Ω I J : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : I → Set Ω) (p : I → ℝ)
    (w : ℝ) (l u : Ω → J → ℝ) (q : Ω → Set J) (α : ℝ)
    (hb : ∀ i, μ.real (B i) ≤ p i) (hp : (∑ i, p i) ≤ α)
    (hg : ∀ ω, (∀ i, ω ∉ B i) → ∀ j, l ω j ≤ w ∧ w ≤ u ω j) :
    μ.real {ω | ∃ j ∈ q ω, ¬ (l ω j ≤ w ∧ w ≤ u ω j)} ≤ α := by
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le B).trans
    ((Finset.sum_le_sum (fun i _ => hb i)).trans hp))
  rintro ω ⟨j,_,hj⟩
  by_contra hn
  exact hj (hg ω (fun i hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)) j)

theorem paired (s q f c y w : ℝ) (hs : 0 ≤ s) (hq : 0 < q) (_hf : 0 ≤ f) (hc : 0 ≤ c)
    (h : q^2*f^2 ≤ s^2) (hy : |y-w| ≤ c*f) : |y-w| ≤ c*(s/q) := by
  rw [← mul_pow] at h
  have hh : q*f ≤ s := le_of_sq_le_sq h hs
  exact hy.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mpr (by rwa [mul_comm])) hc)
end SensorCover
