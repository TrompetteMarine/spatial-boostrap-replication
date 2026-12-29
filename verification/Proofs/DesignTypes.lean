import Design
namespace GapDesign

theorem expect_overlap :
    ∀ (u v b h z : ℝ), b ≤ z → z ≤ b+3*h →
    ¬ (b < max u v ∧ max u v < b+3*h) →
    max (z-u) 0 * max (z-v) 0 =
      if max u v ≤ b then (z-u)*(z-v) else 0 := @overlap

theorem expect_scaled :
    ∀ (u v z H : ℝ), 0 < z →
    z^2*(max (1-u/z) 0 * max (1-v/z) 0 - z^2/H^2) =
      max (z-u) 0 * max (z-v) 0 - z^4/H^2 := @scaled

theorem expect_profile :
    ∀ {I : Type} [Fintype I] (u v c : I → ℝ) (b h H : ℝ) (Q : ℝ → ℝ),
    0 < b → 0 < h →
    (∀ i, ¬ (b < max (u i) (v i) ∧ max (u i) (v i) < b+3*h)) →
    (∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h →
      Q z = ∑ i, c i * (max (1-u i/z) 0 * max (1-v i/z) 0 - z^2/H^2)) →
    ∃ A B D : ℝ, ∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h →
      z^2*Q z = A + B*z + D*z^2 - (∑ i, c i)*z^4/H^2 := @profile

theorem expect_contrast :
    ∀ (A B D W b h H : ℝ) (F : ℝ → ℝ), H ≠ 0 →
    (∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h →
      F z = A + B*z + D*z^2 - W*z^4/H^2) →
    H^2*(F b - 3*F (b+h) + 3*F (b+2*h) - F (b+3*h)) =
      6*h^3*(4*b+6*h)*W := @contrast

theorem expect_recover :
    ∀ {I : Type} [Fintype I] (u v c : I → ℝ) (b h H : ℝ) (Q : ℝ → ℝ),
    0 < b → 0 < h → b+3*h ≤ H/2 →
    (∀ i, ¬ (b < max (u i) (v i) ∧ max (u i) (v i) < b+3*h)) →
    (∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h →
      Q z = ∑ i, c i * (max (1-u i/z) 0 * max (1-v i/z) 0 - z^2/H^2)) →
    H^2*(b^2*Q b - 3*((b+h)^2*Q (b+h)) + 3*((b+2*h)^2*Q (b+2*h)) -
      (b+3*h)^2*Q (b+3*h))/(6*h^3*(4*b+6*h)) = ∑ i, c i := @recover

theorem expect_perturb :
    ∀ (b h H W δ : ℝ) (F G : ℝ → ℝ), 0 < b → 0 < h → 0 ≤ δ →
    H^2*(F b - 3*F (b+h) + 3*F (b+2*h) - F (b+3*h))/(6*h^3*(4*b+6*h)) = W →
    (∀ z, z = b ∨ z = b+h ∨ z = b+2*h ∨ z = b+3*h → |G z - F z| ≤ δ) →
    |H^2*(G b - 3*G (b+h) + 3*G (b+2*h) - G (b+3*h))/(6*h^3*(4*b+6*h)) - W| ≤
      8*δ*H^2/(6*h^3*(4*b+6*h)) := @perturb

#print axioms overlap
#print axioms scaled
#print axioms profile
#print axioms contrast
#print axioms recover
#print axioms perturb
end GapDesign
