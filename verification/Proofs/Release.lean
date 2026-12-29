import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace ReleaseAudit
open Finset

/-- Equality of one functional on each fibre of finite quadratic measurements. -/
theorem perField {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ i x y, K i x y = K i y x) (hp : ∀ x y, P x y = P y x) :
    (∀ y z, (∀ i, K i y y = K i z z) → P y y = P z z) ↔
      ∀ x, P x ∈ Submodule.span ℝ (Set.range fun i => K i x) := by
  constructor
  · intro test x
    have H : (⨅ i, LinearMap.ker (K i x)) ≤ LinearMap.ker (P x) := by
      intro h hh
      have hi := (Submodule.mem_iInf _).mp hh
      have e : ∀ i, K i (x+h) (x+h) = K i (x-h) (x-h) := by
        intro i
        have h0 := LinearMap.mem_ker.mp (hi i)
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
          hs i h x, h0, sub_zero, add_zero, zero_add, zero_sub, sub_neg_eq_add]
      have ep := test _ _ e
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at ep
      apply LinearMap.mem_ker.mpr
      linarith [hp x h]
    exact mem_span_of_iInf_ker_le_ker H
  · intro span y z eq
    have h : ∀ i, K i (y+z) (y-z) = 0 := by
      intro i
      simp only [map_add, map_sub, LinearMap.add_apply]
      linarith [eq i, hs i y z]
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (span (y+z))
    have hz : P (y+z) (y-z) = 0 := by
      rw [← ha]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, h, smul_zero, sum_const_zero]
    simp only [map_add, map_sub, LinearMap.add_apply] at hz
    linarith [hp y z]

/-- Every cross-channel entry survives removal of a common direction in the kernel. -/
theorem invisible {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g x y : E) (a b : ℝ)
    (hs : ∀ u v, K u v = K v u) (h0 : ∀ u, K g u = 0) :
    K (x - a • g) (y - b • g) = K x y := by
  have hx : K x g = 0 := (hs x g).trans (h0 x)
  simp [map_sub, map_smul, h0, hx]

/-- Flipping the second latent coordinate leaves one reading invariant. -/
theorem flip {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x h : E) (u v : ℝ)
    (h₁ : K x h = 0) (h₂ : K h x = 0) :
    K (u • x + v • h) (u • x + v • h) = K (u • x - v • h) (u • x - v • h) := by
  simp [map_sub, map_add, map_smul, h₁, h₂]

theorem corrGap (C a b t : ℝ) :
    C / 4 * (a^2 + b^2 + 2*t*a*b) - C / 4 * (a^2 + b^2 - 2*t*a*b) = C*t*a*b := by ring

/-- Full ordered-pair absolute sum bounds each remote sub-sum by nonnegativity. -/
theorem corrAbs {I : Type} [Fintype I] (x h : I → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hx : (∑ i, x i ^ 2) = 1) (hh : (∑ i, h i ^ 2) = 1) :
    (∑ i, ∑ j, |c/4 * (x i * h j + h i * x j)|) ≤ (Fintype.card I : ℝ)*c/2 := by
  have bound (i j : I) :
      |c/4 * (x i * h j + h i * x j)| ≤ c/8 * (x i ^ 2 + h j ^ 2 + h i ^ 2 + x j ^ 2) := by
    have r : |x i * h j + h i * x j| ≤ (x i ^ 2 + h j ^ 2 + h i ^ 2 + x j ^ 2)/2 := by
      apply abs_le.mpr
      constructor
      · linarith [sq_nonneg (x i + h j),sq_nonneg (h i + x j)]
      · linarith [sq_nonneg (x i - h j),sq_nonneg (h i - x j)]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ c/4 by linarith)]
    refine (mul_le_mul_of_nonneg_left r (show 0 ≤ c/4 by linarith)).trans ?_
    exact le_of_eq (by ring)
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => bound i j))).trans ?_
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hx, hh]
  exact le_of_eq (by ring)
end ReleaseAudit
