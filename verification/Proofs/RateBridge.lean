import Lift
import GaussianSquare
import Mix
import Risk
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Selected deterministic reductions and sign calculations from Theorem 1 of I013.
The cell coordinates and the likelihood formula, when used, are inputs.
All finite minimizations are explicit, without a monotonicity assumption.
-/
namespace RateBridge
open Finset
noncomputable section

/-- Here A is the uncapped archive term, t the sampling slope. -/
theorem finiteProfile {I : Type} (S : Finset I) (hS : S.Nonempty)
    (b s : I → ℝ) (C A t : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hs : ∀ i ∈ S, 0 ≤ s i) :
    let r := min C (A + S.inf' hS (fun i => b i + t * s i))
    let l := min C (S.inf' hS (fun i => max (b i) (t * s i)))
    max (min C A) l ≤ r ∧ r ≤ min C A + 2 * l := by
  let B := S.inf' hS (fun i => b i + t * s i)
  let M := S.inf' hS (fun i => max (b i) (t * s i))
  have hM : 0 ≤ M := Finset.le_inf' hS _ fun i hi =>
    (hb i hi).trans (le_max_left _ _)
  have hlo : M ≤ B := by
    refine Finset.le_inf' hS _ fun i hi => ?_
    have h : M ≤ max (b i) (t * s i) :=
      Finset.inf'_le (fun j => max (b j) (t * s j)) hi
    exact h.trans (max_le (le_add_of_nonneg_right (mul_nonneg ht (hs i hi)))
        (le_add_of_nonneg_left (hb i hi)))
  have hup : B ≤ 2 * M := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hS (fun j => max (b j) (t * s j))
    have hj : B ≤ b i + t * s i := Finset.inf'_le (fun j => b j + t * s j) hi
    have e : M = max (b i) (t * s i) := he
    rw [e]
    linarith [le_max_left (b i) (t * s i), le_max_right (b i) (t * s i)]
  change max (min C A) (min C M) ≤ min C (A + B) ∧
    min C (A + B) ≤ min C A + 2 * min C M
  refine ⟨max_le (min_le_min le_rfl (by linarith)) (min_le_min le_rfl (by linarith)), ?_⟩
  rcases le_total C A with a|a
  · rw [min_eq_left a]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by
      have := le_min hC hM
      linarith))
  rw [min_eq_right a]
  rcases le_total C M with m|m
  · rw [min_eq_left m]
    exact (min_le_left _ _).trans (by linarith)
  rw [min_eq_right m]
  exact (min_le_right _ _).trans (by linarith)

/-- Every width smaller than R = l/t must admit the perturbation budget l. -/
theorem budget {I : Type} (S : Finset I) (hS : S.Nonempty) (b s : I → ℝ)
    (C t : ℝ) (ht : 0 < t) (i : I) (hi : i ∈ S) :
    let l := min C (S.inf' hS (fun j => max (b j) (t * s j)))
    s i < l / t → l ≤ b i := by
  intro l h
  have he : l ≤ max (b i) (t * s i) :=
    (min_le_right _ _).trans (Finset.inf'_le (fun j => max (b j) (t * s j)) hi)
  have hlt : t * s i < l := by rw [mul_comm]; exact (lt_div_iff₀ ht).mp h
  exact (le_max_iff.mp he).resolve_right (not_le.mpr hlt)

/-- A bound for the logarithm in both the covariance likelihood and (Q). -/
theorem logKernel (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/4) :
    -Real.log (1-x) ≤ (4/3)*x := by
  have hp : 0 < 1-x := by linarith
  have hi : (1-x)⁻¹ ≤ 1+(4/3)*x := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith
  linarith [Real.one_sub_inv_le_log_of_pos hp]

/-- From the determinant formula to the exponential overlap bound on p. 15. -/
theorem gaussianOverlap (u θ N : ℝ) (hu : |u| ≤ 1) (ht : |θ| ≤ 1/2) (hN : 0 ≤ N) :
    (1-θ^2*u^2) ^ (-N/2) ≤ Real.exp (N*θ^2*u^2) := by
  have hu2 : u^2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
  have ht2 : θ^2 ≤ 1/4 := by nlinarith [sq_abs θ, abs_nonneg θ]
  have hl : 0 ≤ θ^2*u^2 := by positivity
  have hh : θ^2*u^2 ≤ 1/4 := (mul_le_of_le_one_right (sq_nonneg θ) hu2).trans ht2
  rw [Real.rpow_def_of_pos (by linarith : 0 < 1-θ^2*u^2), Real.exp_le_exp]
  have H := mul_le_mul_of_nonneg_left (logKernel _ hl hh) hN
  nlinarith only [H, mul_nonneg hN hl]

/-- One eigenvalue's contribution to log M on p. 17. -/
theorem logPair (t μ : ℝ) (h : |t * μ| ≤ 1/4) :
    -(1/2) * Real.log (1-4*t^2*μ^2) ≤ (8/3)*t^2*μ^2 := by
  have a : (t*μ)^2 ≤ 1/16 := by nlinarith [sq_abs (t*μ), abs_nonneg (t*μ)]
  rw [mul_pow] at a
  linarith [logKernel (4*t^2*μ^2) (by positivity) (by linarith)]

/-- The archive spike at the Gaussian grid null. -/
theorem archiveExponent (m p C c : ℝ) (hm : 0 < m) (hp : 0 < p) (hC : 0 < C) :
    let A := C * min 1 (Real.sqrt (p/m))
    m * (2*c*A/C)^2 / p ≤ 4*c^2 := by
  intro A
  have hmn : 0 ≤ min 1 (Real.sqrt (p/m)) := le_min zero_le_one (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ hmn (min_le_right 1 (Real.sqrt (p/m))) 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  calc
    m * (2*c*A/C)^2 / p = (m*4*c^2/p) * (min 1 (Real.sqrt (p/m)))^2 := by
      unfold A
      field_simp
      ring
    _ ≤ (m*4*c^2/p) * (p/m) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by field_simp; ring

/-- The Gaussian cell spike, using the rank bound and the exact scale for t. -/
theorem cellExponent (m p C c D H n l t : ℝ) (hm : 0 < m) (hp : 0 < p)
    (hC : 0 < C) (hn : 0 < n) (hl : 0 < l)
    (ht2 : t^2 = C^2 * (p/m) / n) (hD : D ≤ 4*H^2 / (l/t)^2) :
    m * D * (2*c*l/C)^2 / p ≤ 16*c^2*H^2/n := by
  calc
    _ ≤ m * (4*H^2 / (l/t)^2) * (2*c*l/C)^2 / p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD hm.le) (sq_nonneg _)) hp.le
    _ = (16*c^2*H^2*m/(C^2*p))*t^2 := by field_simp; ring
    _ = _ := by rw [ht2]; field_simp; ring


/-- Averaging locations with equal cell labels, allowing unoccupied cells. -/
def cellWeight {I J : Type} [Fintype I] [DecidableEq J] (cell : I → J) (i j : I) : ℝ :=
  if cell j = cell i then ((univ.filter (fun k => cell k = cell i)).card : ℝ)⁻¹ else 0

theorem cellRows {I J : Type} [Fintype I] [DecidableEq J] (cell : I → J) (i : I) :
    (∀ j, 0 ≤ cellWeight cell i j) ∧ ∑ j, cellWeight cell i j = 1 := by
  constructor
  · intro j
    unfold cellWeight
    split <;> positivity
  · have hh : 0 < ((univ.filter (fun k => cell k = cell i)).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨i, by simp⟩ :
        0 < (univ.filter (fun k => cell k = cell i)).card)
    unfold cellWeight
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hh.ne'

theorem cellProjector {I J : Type} [Fintype I] [DecidableEq J] (cell : I → J) (i k : I) :
    cellWeight cell i k = cellWeight cell k i ∧
    ∑ j, cellWeight cell i j * cellWeight cell j k = cellWeight cell i k := by
  constructor
  · by_cases eq : cell i = cell k
    · simp [cellWeight,eq]
    · simp [cellWeight,eq,Ne.symm eq]
  · have go (j : I) : cellWeight cell i j * cellWeight cell j k =
        cellWeight cell i j * cellWeight cell i k := by
      by_cases hj : cell j = cell i
      · simp [cellWeight,hj]
      · simp [cellWeight,hj]
    simp_rw [go]
    rw [← sum_mul, (cellRows cell i).2, one_mul]

/-- At every width the normalized change obeys the corresponding budget.
Use w = (1-κ)/D_s for signed drift and w = 1_{d>s} for absolute drift. -/
theorem cellDrift {I J : Type} [Fintype I] [Nonempty I] [DecidableEq J] (cell : I → J)
    (w : I → I → ℝ) (Δ R s b : ℝ) (hd : 0 ≤ Δ) (hb : 0 ≤ b)
    (hw : ∀ i j, |w i j| ≤ 36/11)
    (hz : R ≤ s → ∀ i j, cell j = cell i → w i j = 0)
    (hsmall : s < R → Δ * (36/11) ≤ b) :
    |Δ * ((∑ i, ∑ j, cellWeight cell i j * w i j) / Fintype.card I)| ≤ b := by
  rcases le_or_gt R s with h|h
  · have zero (i j : I) : cellWeight cell i j * w i j = 0 := by
      by_cases hij : cell j = cell i
      · rw [hz h i j hij, mul_zero]
      · simp [cellWeight,hij]
    simpa [zero] using hb
  · have row (i : I) : |∑ j, cellWeight cell i j * w i j| ≤ 36/11 := by
      calc
        _ ≤ ∑ j, |cellWeight cell i j * w i j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, cellWeight cell i j * (36/11) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hn := (cellRows cell i).1 j
          rw [abs_mul, abs_of_nonneg hn]
          exact mul_le_mul_of_nonneg_left (hw _ _) hn
        _ = _ := by rw [← sum_mul, (cellRows cell i).2, one_mul]
    have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    rw [abs_mul, abs_of_nonneg hd, abs_div, abs_of_pos hn]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hd) (hsmall h)
    apply (div_le_iff₀ hn).mpr
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
    simpa [mul_comm] using ha

/-- Inner product for two directions with coordinates ±1/√p, after cancelling √p. -/
def overlap {p : ℕ} (v w : Fin p → Bool) : ℝ :=
  (∑ i, if w i = v i then (1:ℝ) else -1) / p

/-- Compute the sign moment generating function as a genuine uniform finite sum,
conditional on any fixed first direction. -/
theorem signMGF {p : ℕ} (hp : 0 < p) (v : Fin p → Bool) (t : ℝ) :
    (∑ w : Fin p → Bool, ((2:ℝ)^p)⁻¹ * Real.exp (t * overlap v w)) ≤
      Real.exp (t^2 / (2*p)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let f (i : Fin p) (b : Bool) : ℝ := Real.exp ((t/p) * if b = v i then 1 else -1)
  have hc (i : Fin p) : ∑ b, f i b = 2 * Real.cosh (t/p) := by
    unfold f
    cases hv : v i <;> simp [hv, Fintype.sum_bool, Real.cosh_eq] <;> ring
  have he (w : Fin p → Bool) : Real.exp (t * overlap v w) = ∏ i, f i (w i) := by
    unfold overlap
    rw [← mul_div_assoc, mul_div_right_comm, Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  rw [← Finset.mul_sum, ← Fintype.prod_sum f]
  simp_rw [hc]
  rw [prod_const, card_univ, Fintype.card_fin, mul_pow, inv_mul_cancel_left₀ (by positivity)]
  have heq : (p:ℝ) * ((t/p)^2 / 2) = t^2 / (2*p) := by field_simp; ring
  have hl := pow_le_pow_left₀ (Real.cosh_pos (t/p)).le (Real.cosh_le_exp_half_sq (t/p)) p
  rwa [← Real.exp_nat_mul, heq] at hl


/-- The uniform mass on sign vectors is normalized, even in dimension zero. -/
theorem mass (p : ℕ) :
    (∑ _ : Fin p → Bool, ((2:ℝ)^p)⁻¹) = 1 := by
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- The finite sign mixture on p. 15, using the integrated Gaussian identity. -/
theorem signSquare {p : ℕ} (hp : 0 < p) (d : ℝ) (hd : 0 ≤ d)
    (ht : 2 * (d / p) < 1) :
    (∑ v : Fin p → Bool, ∑ w : Fin p → Bool,
      ((2:ℝ)^p)⁻¹ * ((2:ℝ)^p)⁻¹ * Real.exp (d * (overlap v w)^2)) ≤
      (Real.sqrt (1 - 2 * (d / p)))⁻¹ := by
  let r := ((2:ℝ)^p)⁻¹
  let B := (Real.sqrt (1 - 2 * (d / p)))⁻¹
  obtain ⟨hi,he⟩ := SensorSquare.square d p ht
  have one (v : Fin p → Bool) :
      ∑ w : Fin p → Bool, r * Real.exp (d * (overlap v w)^2) ≤ B :=
    (SensorLift.lift univ (fun _ => r) (overlap v) d p hd (signMGF hp v) hi).trans_eq he
  calc
    _ ≤ ∑ _v : Fin p → Bool, r * B := by
      refine Finset.sum_le_sum fun v _ => ?_
      simpa only [Finset.mul_sum, ← mul_assoc, r] using
        mul_le_mul_of_nonneg_left (one v) (show 0 ≤ r by unfold r; positivity)
    _ = _ := by rw [← sum_mul, show (∑ _ : Fin p → Bool, r) = 1 from mass p, one_mul]

open MeasureTheory

/-- Event transfer for the sign mixture.  The likelihood inner product bound,
integrability and the map to observations are supplied by the experiment. -/
theorem signTransfer {p : ℕ} (hp : 0 < p) {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Measure H) (obs : H → Ω)
    (L : (Fin p → Bool) → Ω → ℝ) (d ρ : ℝ) (hd : 0 ≤ d) (ht : 2 * (d / p) < 1)
    (hr : 0 ≤ ρ) (hr' : (Real.sqrt (1 - 2 * (d / p)))⁻¹ ≤ 1 + ρ^2)
    (hi : ∀ i, Integrable (L i) μ) (h1 : ∀ i, (∫ ω, L i ω ∂μ) = 1)
    (hj : ∀ i j, Integrable (fun ω => L i ω * L j ω) μ)
    (hk : ∀ i j, (∫ ω, L i ω * L j ω ∂μ) ≤ Real.exp (d * (overlap i j)^2))
    (he : ∀ A : Set Ω, MeasurableSet A → η.real (obs ⁻¹' A) =
      ∫ ω, A.indicator (fun a => ∑ i, ((2:ℝ)^p)⁻¹ * L i a) ω ∂μ) :
    ∀ A : Set Ω, MeasurableSet A → μ.real A ≤ η.real (obs ⁻¹' A) + ρ := by
  exact SensorMix.transfer μ η obs univ (fun _ => ((2:ℝ)^p)⁻¹) L
    (fun i j => Real.exp (d * (overlap i j)^2)) ρ hr
    (fun _ _ => by positivity) (mass p) (fun i _ => hi i) (fun i _ => h1 i)
    (fun i _ j _ => hj i j) (fun i _ j _ => hk i j)
    ((signSquare hp d hd ht).trans hr') he


/-- Bounding the number of occupied cells by the square of the mesh count. -/
theorem mesh (H R : ℝ) (hr : 0 < R) (h : R ≤ H/6) :
    (⌈H/R⌉₊ : ℝ)^2 ≤ 4 * H^2 / R^2 := by
  have hh : 1 ≤ H/R := (le_div_iff₀ hr).mpr (by linarith)
  have hc : (⌈H/R⌉₊ : ℝ) ≤ 2*(H/R) := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ H/R)]
  exact (pow_le_pow_left₀ (by positivity) hc 2).trans_eq (by ring)

/-- Cancellation of the rare-event scale in the cell construction for (M). -/
theorem rareCell (p m c₀ C H n l D t a : ℝ) (hp : 0 < p) (hm : 0 < m)
    (hc : 0 < c₀) (hC : 0 < C) (hH : 0 < H) (hn : 0 < n) (hl : 0 < l)
    (ht : t = C * (p/m)^a / Real.sqrt n) (hD : D ≤ 4*H^2/(l/t)^2) :
    l * (c₀ * (p/m))^(-a) * Real.sqrt D ≤ 2*C*c₀^(-a)*H/Real.sqrt n := by
  have hp0 : 0 < p/m := by positivity
  have hpa : 0 < (p/m)^a := Real.rpow_pos_of_pos hp0 _
  have ht0 : 0 < t := by rw [ht]; positivity
  have hs : Real.sqrt D ≤ 2*H*t/l := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hD.trans_eq ?_⟩
    field_simp
    ring
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) (le_of_eq ?_)
  rw [Real.mul_rpow hc.le hp0.le, Real.rpow_neg hp0.le, ht]
  field_simp
  ring

/-- An explicit choice of mixture radius, avoiding an asymptotic smallness step. -/
theorem smallRadius (x ρ : ℝ) (hx : 0 ≤ x) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (hb : x ≤ ρ^2/4) :
    2*x < 1 ∧ (Real.sqrt (1-2*x))⁻¹ ≤ 1 + ρ^2 := by
  have hx4 : x ≤ 1/4 := by nlinarith
  have h : 0 < 1-2*x := by linarith
  have hlt : 1-2*x ≤ Real.sqrt (1-2*x) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  rw [← one_div]
  refine ⟨by linarith, (one_div_le_one_div_of_le h hlt).trans ?_⟩
  apply (div_le_iff₀ h).mpr
  nlinarith only [hb, mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr hx4)]

/-- Both lower-bound conclusions in the sign-mixture experiment. The likelihood
identity, separation, integrability and coverage of the proposed set are explicit
inputs. The event bound, testing losses and expected size are conclusions. -/
theorem pairedLower {p : ℕ} (hp : 0 < p) {Ω H T : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] [PseudoMetricSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Measure H) [IsProbabilityMeasure η]
    (obs : H → Ω) (L : (Fin p → Bool) → Ω → ℝ) (d ρ : ℝ)
    (hd : 0 ≤ d) (hr : 0 ≤ ρ) (hr1 : ρ ≤ 1) (hb : d/p ≤ ρ^2/4)
    (hi : ∀ i, Integrable (L i) μ) (h1 : ∀ i, (∫ ω, L i ω ∂μ) = 1)
    (hj : ∀ i j, Integrable (fun ω => L i ω * L j ω) μ)
    (hk : ∀ i j, (∫ ω, L i ω * L j ω ∂μ) ≤ Real.exp (d * (overlap i j)^2))
    (he : ∀ A : Set Ω, MeasurableSet A → η.real (obs ⁻¹' A) =
      ∫ ω, A.indicator (fun a => ∑ i, ((2:ℝ)^p)⁻¹ * L i a) ω ∂μ)
    (alt : H → T) (x : T) (est : Ω → T) (I : Ω → Set T)
    (D : Ω → ℝ) (δ α : ℝ) (hδ : 0 < δ) (hg : ∀ z, δ ≤ dist x (alt z))
    (hme : MeasurableSet {ω | dist (est ω) x < δ/2})
    (h0e : Integrable (fun ω => dist (est ω) x) μ)
    (h1e : Integrable (fun z => dist (est (obs z)) (alt z)) η)
    (hm : MeasurableSet {ω | x ∈ I ω ∧ D ω < δ})
    (h0d : μ.real {ω | x ∉ I ω} ≤ α) (h1d : η.real {z | alt z ∉ I (obs z)} ≤ α)
    (heb : ∀ ω a b, a ∈ I ω → b ∈ I ω → dist a b ≤ D ω)
    (hn : ∀ ω, 0 ≤ D ω) (hid : Integrable D μ) :
    δ*(1-ρ)/4 ≤ max (∫ ω, dist (est ω) x ∂μ) (∫ z, dist (est (obs z)) (alt z) ∂η) ∧
    δ*(1-2*α-ρ) ≤ ∫ ω, D ω ∂μ := by
  obtain ⟨ht,hs⟩ := smallRadius (d/p) ρ (by positivity) hr hr1 hb
  have tr := signTransfer hp μ η obs L d ρ hd ht hr hs hi h1 hj hk he
  exact ⟨SensorRisk.testing μ η obs alt x est δ ρ hδ hg tr hme h0e h1e,
         SensorRisk.diameter μ η obs alt x I D δ ρ α hδ hg tr hm h0d h1d heb hn hid⟩

end
end RateBridge
