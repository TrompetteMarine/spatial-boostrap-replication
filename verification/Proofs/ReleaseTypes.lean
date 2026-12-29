import Release
namespace ReleaseAudit

theorem expect_perField :
    ∀ {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (K : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
    (∀ i x y, K i x y = K i y x) → (∀ x y, P x y = P y x) →
    ((∀ y z, (∀ i, K i y y = K i z z) → P y y = P z z) ↔
      ∀ x, P x ∈ Submodule.span ℝ (Set.range fun i => K i x)) := @perField

theorem expect_invisible :
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g x y : E) (a b : ℝ),
    (∀ u v, K u v = K v u) → (∀ u, K g u = 0) →
      K (x - a • g) (y - b • g) = K x y := @invisible

theorem expect_flip :
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x h : E) (u v : ℝ),
    K x h = 0 → K h x = 0 →
    K (u • x + v • h) (u • x + v • h) = K (u • x - v • h) (u • x - v • h) := @flip

theorem expect_corrGap : ∀ (C a b t : ℝ),
    C / 4 * (a^2 + b^2 + 2*t*a*b) - C / 4 * (a^2 + b^2 - 2*t*a*b) = C*t*a*b := @corrGap

theorem expect_corrAbs : ∀ {I : Type} [Fintype I] (x h : I → ℝ) (c : ℝ),
    0 ≤ c → (∑ i, x i ^ 2) = 1 → (∑ i, h i ^ 2) = 1 →
    (∑ i, ∑ j, |c/4 * (x i * h j + h i * x j)|) ≤ (Fintype.card I : ℝ)*c/2 := @corrAbs

#print axioms perField
#print axioms invisible
#print axioms flip
#print axioms corrGap
#print axioms corrAbs
end ReleaseAudit
