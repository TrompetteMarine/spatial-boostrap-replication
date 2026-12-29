import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Scalar cell construction of the lower bound. The Gaussian moment and
   divergence identities are inputs to these reductions, not outputs. -/
namespace Cells17

theorem balance (S : Finset ℝ) (hne : S.Nonempty) (b : ℝ → ℝ)
    (C A t H : ℝ) (hC : 0 < C) (hA : 0 ≤ A) (ht : 0 < t)
    (hs : ∀ s ∈ S, 0 < s ∧ s ≤ H/6) :
    let l := min C (S.inf' hne (fun s => max (b s) (t*s)))
    let R := l/t
    let r := min C (A + S.inf' hne (fun s => b s + t*s))
    0 < l ∧ r ≤ A + 2*l ∧ (∀ s ∈ S, s < R → l ≤ b s) ∧
    (H/6 < R → ∀ s ∈ S, l ≤ b s) := by
  intro l R r
  let M := S.inf' hne (fun s => max (b s) (t*s))
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hne (fun s => max (b s) (t*s))
  have hiM : M = max (b i) (t*i) := he
  have hm : 0 < M := (mul_pos ht (hs i hi).1).trans_le
    ((le_max_right _ _).trans_eq hiM.symm)
  have hl : 0 < l := lt_min hC hm
  have hsmall (s : ℝ) (hs' : s ∈ S) (hr : s < R) : l ≤ b s := by
    have hu : l ≤ max (b s) (t*s) := (min_le_right _ _).trans
      (Finset.inf'_le (fun j => max (b j) (t*j)) hs')
    have hts : t*s < l := by rw [mul_comm]; exact (lt_div_iff₀ ht).mp hr
    exact (le_max_iff.mp hu).resolve_right (not_le.mpr hts)
  refine ⟨hl, ?_, hsmall, fun hr s h => hsmall s h ((hs s h).2.trans_lt hr)⟩
  rcases le_total C M with hc | hc
  · have hc' : l = C := min_eq_left hc
    exact (show r ≤ C from min_le_left _ _).trans (by linarith)
  · have heq : l = max (b i) (t*i) := (min_eq_right hc).trans hiM
    have hr : r ≤ A + (b i + t*i) := (min_le_right _ _).trans
      (add_le_add_left (Finset.inf'_le (fun s => b s + t*s) hi) A)
    rw [heq]
    linarith [le_max_left (b i) (t*i), le_max_right (b i) (t*i)]

/-- Diagonal trace penalty in an orthonormal basis adapted to the projection.
    V represents the squared compressed Frobenius norm. -/
theorem tracePenalty {I : Type} (S : Finset I) (z : I → ℝ) (V F : ℝ)
    (hv : V ≤ F^2) (hz : (∑ i ∈ S, (z i)^2) ≤ F^2) :
    2*V + (∑ i ∈ S, z i)^2 ≤ ((S.card:ℝ)+2)*F^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) z
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  linarith

theorem switchMean (c l e v : ℝ) (he : 0 < e) (hcl : 0 ≤ c*l) :
    e * (Real.sqrt (c*l/e))^2 * v = c*l*v := by
  rw [Real.sq_sqrt (div_nonneg hcl he.le), mul_div_cancel₀ _ he.ne']

theorem switchPower (u e ν : ℝ) (hu : 0 ≤ u) (he : 0 < e) (hp : 0 < ν) :
    e * (u/e)^ν = (u * e^(-(1-1/ν)))^ν := by
  have hex : -(1-1/ν)*ν = 1 + (-ν) := by field_simp; ring
  rw [Real.div_rpow hu he.le, Real.mul_rpow hu (by positivity), ← Real.rpow_mul he.le,
    hex, Real.rpow_add he, Real.rpow_one, Real.rpow_neg he.le]
  ring

theorem rankPenalty (m c₀ C H n l D a : ℝ)
    (hm : 0 < m) (hk : 0 < c₀) (hC : 0 < C) (hH : 0 < H)
    (hn : 0 < n) (hl : 0 < l) (hd : 1 ≤ D) :
    let t := C * m^(-a) / Real.sqrt n
    D ≤ 4*H^2 / (l/t)^2 →
    l * (c₀/m)^(-a) * Real.sqrt (D+2) ≤ 4*C*c₀^(-a)*H/Real.sqrt n := by
  intro t hr
  have ht : 0 < t := by unfold t; positivity
  have hs : Real.sqrt (D+2) ≤ 4*H*t/l := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (show D+2 ≤ 4*D by linarith).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 4 by norm_num)).trans_eq ?_
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ l*(c₀/m)^(-a))).trans_eq ?_
  have hma : 0 < m^(-a) := by positivity
  rw [Real.div_rpow hk.le hm.le]
  unfold t
  field_simp
  ring

/-- U is the absolute raw ν-moment of the unswitched quadratic form.
    The factor 2^ν accounts for centring. -/
theorem switchedBound (m c₀ C H n l D ν c L F U : ℝ)
    (hm : 0 < m) (hk : 0 < c₀) (hC : 0 < C) (hH : 0 < H)
    (hn : 0 < n) (hl : 0 < l) (hd : 1 ≤ D) (hp : 1 < ν)
    (hc : 0 ≤ c) (hf : 0 ≤ F) :
    let a := 1-1/ν
    let t := C * m^(-a) / Real.sqrt n
    let e := c₀/m
    D ≤ 4*H^2 / (l/t)^2 →
    8*c*c₀^(-a)*H ≤ L*Real.sqrt n →
    U ≤ (Real.sqrt (D+2)*F)^ν →
    (2:ℝ)^ν * e * (c*l/e)^ν * U ≤ (L*C*F)^ν := by
  intro a t e hr hu hv
  have he : 0 < e := div_pos hk hm
  have hrk := rankPenalty m c₀ C H n l D a hm hk hC hH hn hl hd hr
  have hfe : 0 ≤ c*l*e^(-a) := by positivity
  have hpr : 0 < ν := by linarith
  calc
    _ ≤ (2:ℝ)^ν * e * (c*l/e)^ν * (Real.sqrt (D+2)*F)^ν :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (2*(c*l*e^(-a))*(Real.sqrt (D+2)*F))^ν := by
      rw [mul_assoc ((2:ℝ)^ν) e, switchPower (c*l) e ν (by positivity) he hpr]
      rw [Real.mul_rpow (by positivity : 0 ≤ 2*(c*l*e^(-a))) (by positivity),
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hfe]
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ hpr.le
      calc
        _ = 2*c*F * (l*(c₀/m)^(-a)*Real.sqrt (D+2)) := by unfold e; ring
        _ ≤ 2*c*F * (4*C*c₀^(-a)*H/Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hrk (by positivity)
        _ = (8*c*c₀^(-a)*H / Real.sqrt n) * C * F := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mpr hu)
            hC.le) hf

theorem logLoss (x : ℝ) (hx : 0 ≤ x) :
    (2*x - Real.log (1+2*x))/2 ≤ x^2 := by
  let f (z : ℝ) := Real.log z - z + (z-1)*(z-1)/2
  have hd (z : ℝ) (hz : 1 ≤ z) :
      HasDerivAt f (z⁻¹-1+(1*(z-1)+(z-1)*1)/2) z := by
    have hid := hasDerivAt_id' z
    have hg := hid.sub_const 1
    exact ((Real.hasDerivAt_log (by linarith : z ≠ 0)).sub hid).add ((hg.mul hg).div_const 2)
  have hh : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hh' : 1 ≤ z := interior_subset hz
      have hz0 : 0 < z := by linarith
      rw [(hd z hh').deriv]
      apply nonneg_of_mul_nonneg_right _ hz0
      field_simp
      nlinarith [sq_nonneg (z-1)]
  have he : f 1 ≤ f (1+2*x) := hh (Set.mem_Ici.mpr (le_refl (1:ℝ))) (Set.mem_Ici.mpr (show 1 ≤ 1+2*x by linarith)) (by linarith)
  unfold f at he
  rw [Real.log_one] at he
  linarith

/-- From the log-determinant expression in the alternative-to-null direction
    to a dimension-free constant when H^2/n stays bounded. -/
theorem gaussianCost (m C H n l D c : ℝ)
    (hm : 0 < m) (hC : 0 < C) (hn : 0 < n) (hl : 0 < l) (hd : 0 ≤ D) (hc : 0 ≤ c) :
    let t := C / Real.sqrt m / Real.sqrt n
    let x := c*l/C
    D ≤ 4*H^2 / (l/t)^2 →
    m*D*((2*x - Real.log (1+2*x))/2) ≤ 4*c^2*H^2/n := by
  intro t x hr
  have ht : 0 < t := by unfold t; positivity
  have hts : t^2 = C^2 / m / n := by
    unfold t
    rw [div_pow, div_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hm.le]
  calc
    _ ≤ m*D*x^2 := mul_le_mul_of_nonneg_left (logLoss x (by unfold x; positivity)) (by positivity)
    _ ≤ m*(4*H^2 / (l/t)^2)*x^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr hm.le) (sq_nonneg _)
    _ = (4*c^2*H^2*m/C^2)*t^2 := by unfold x; field_simp; ring
    _ = _ := by rw [hts]; field_simp; ring

end Cells17
