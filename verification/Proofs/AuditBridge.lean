import MeanBridge
import Drift

/-! Proposition 3 at a fixed width. The three arrays can be dependent across
samples. In particular, audited observations may be included in the target sample.
Only within-array independence is used. -/
namespace AuditBridge
open MeasureTheory ProbabilityTheory Finset
noncomputable section

/-- A sample of scalar readings with common mean and centered moment scale K. -/
structure Sample {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ) where
  n : ℕ
  X : Fin n → Ω → ℝ
  a : ℝ
  K : ℝ
  hn : 0 < n
  hk : 0 < K
  hm : ∀ i, Measurable (X i)
  hi : iIndepFun X μ
  hint : ∀ i, Integrable (X i) μ
  he : ∀ i, (∫ ω, X i ω ∂μ) = a
  hv : ∀ i, Integrable (fun ω => |X i ω - a|^p) μ
  hb : ∀ i, (∫ ω, |X i ω - a|^p ∂μ) ≤ K^p

noncomputable def avg {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} (S : Sample μ p) (ω : Ω) : ℝ :=
  (∑ i, S.X i ω) / S.n

noncomputable def rad {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} (S : Sample μ p) (α : ℝ) : ℝ :=
  (6/α)^(1/p)*S.K/(S.n:ℝ)^(1-1/p)

theorem one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p α : ℝ) (S : Sample μ p) (hp : 1 < p) (h2 : p ≤ 2) (ha : 0 < α) (h1 : α ≤ 1) :
    0 < rad S α ∧ Integrable (avg S) μ ∧
    μ.real {ω | rad S α < |avg S ω-S.a|} ≤ α/3 ∧
    (∫ ω, |avg S ω-S.a| ∂μ) ≤ rad S α := by
  let Z (i : Fin S.n) (ω : Ω) := S.X i ω - S.a
  have hm (i : Fin S.n) : Measurable (Z i) := (S.hm i).sub measurable_const
  have hi : iIndepFun Z μ := S.hi.comp (fun _ z => z-S.a)
    (fun _ => measurable_id'.sub measurable_const)
  have he (i : Fin S.n) : (∫ ω, Z i ω ∂μ) = 0 := by
    unfold Z
    rw [integral_sub (S.hint i) (integrable_const _), S.he i]
    simp
  have hn : (0:ℝ) < S.n := by exact_mod_cast S.hn
  have hc : 0 < (univ : Finset (Fin S.n)).card := by simpa using S.hn
  have hk := S.hk
  have hp0 : 0 < p := by linarith
  have hr : 0 < rad S α := by unfold rad; positivity
  have hmean : Integrable (avg S) μ :=
    (integrable_finset_sum univ (fun i _ => S.hint i)).div_const _
  have hid (ω : Ω) : (∑ i, Z i ω) / S.n = avg S ω - S.a := by
    unfold Z avg
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ hn.ne']
  refine ⟨hr,hmean,?_,?_⟩
  · have h := MeanBridge.radius μ univ Z p S.K (α/3) hp h2 hk (by positivity)
      hc hm hi he S.hv S.hb
    simpa only [card_univ,Fintype.card_fin,hid,show 2/(α/3) = 6/α by ring,rad] using h
  · obtain ⟨hv,hb⟩ := MeanBridge.average μ univ Z p (S.K^p) hp h2 hc hm hi he S.hv S.hb
    simp only [card_univ,Fintype.card_fin,hid] at hv hb
    have hu : 2*S.K^p / (S.n:ℝ)^(p-1) ≤ (rad S α)^p := by
      unfold rad
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hk.le, ← Real.rpow_mul hn.le,
        show (1-1/p)*p = p-1 by rw [sub_mul,one_mul,div_mul_cancel₀ _ hp0.ne'],
        ← Real.rpow_mul (by positivity : 0 ≤ 6/α),div_mul_cancel₀ _ hp0.ne',Real.rpow_one]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mpr (by linarith)) (by positivity))
        (by positivity)
    have hi0 : Integrable (fun ω => |avg S ω-S.a|) μ :=
      (hmean.sub (integrable_const S.a)).abs
    let r := rad S α
    let c := p*r^(p-1)
    have hci : Integrable (fun ω => c * |avg S ω-S.a|) μ := hi0.const_mul _
    have hri : Integrable (fun ω => (p-1)*r^p + |avg S ω-S.a|^p) μ :=
      (integrable_const _).add hv
    have hx := integral_mono hci hri
      (fun ω => MeanBridge.tangent r _ p hr.le (abs_nonneg (avg S ω-S.a)) hp)
    rw [integral_const_mul,integral_add (integrable_const _) hv, integral_const,
      measureReal_univ_eq_one,one_smul] at hx
    have hc0 : 0 < c := mul_pos hp0 (Real.rpow_pos_of_pos hr _)
    apply le_of_mul_le_mul_left _ hc0
    have hid' : c * rad S α = p * r^p := by
      change p * r^(p-1) * r = p * r^p
      rw [mul_assoc, ← Real.rpow_add_one hr.ne',sub_add_cancel]
    rw [hid']
    exact hx.trans (by have h : (∫ ω, |avg S ω-S.a|^p ∂μ) ≤ r^p := hb.trans hu; linarith)


/-- The order is target readings, archive corrections, then audited squares. -/
noncomputable def upper {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}
    (X Y Z : Sample μ p) (α : ℝ) (ω : Ω) : ℝ :=
  |avg X ω + avg Y ω - avg Z ω| + (rad X α + rad Y α + rad Z α)

/-- Proposition 3's upper procedure. Coverage and an expected positive excess
bound for all three actual sample means, without cross-sample independence. -/
theorem audit {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p α : ℝ) (X Y Z : Sample μ p) (hp : 1 < p) (h2 : p ≤ 2) (ha : 0 < α) (h1 : α ≤ 1) :
    μ.real {ω | upper X Y Z α ω < |X.a + Y.a - Z.a|} ≤ α ∧
    Integrable (fun ω => max (upper X Y Z α ω - |X.a + Y.a - Z.a|) 0) μ ∧
    (∫ ω, max (upper X Y Z α ω - |X.a + Y.a - Z.a|) 0 ∂μ) ≤
      2 * (rad X α + rad Y α + rad Z α) := by
  obtain ⟨rx,ix,hx,ex⟩ := one μ p α X hp h2 ha h1
  obtain ⟨ry,iy,hy,ey⟩ := one μ p α Y hp h2 ha h1
  obtain ⟨rz,iz,hz,ez⟩ := one μ p α Z hp h2 ha h1
  refine ⟨DriftAudit.calibrate μ _ _ _ _ _ _ _ _ _ α hx hy hz, ?_⟩
  let R := rad X α + rad Y α + rad Z α
  let E (A : Sample μ p) (ω : Ω) := |avg A ω - A.a|
  let F (ω : Ω) := max (upper X Y Z α ω - |X.a + Y.a - Z.a|) 0
  have ma (A : Sample μ p) : Measurable (avg A) :=
    (univ.measurable_sum (fun i _ => A.hm i)).div_const _
  have mf : Measurable F := by
    have hu : Measurable (upper X Y Z α) :=
      (continuous_abs.measurable.comp (((ma X).add (ma Y)).sub (ma Z))).add measurable_const
    exact (hu.sub measurable_const).max measurable_const
  have iX : Integrable (E X) μ := (ix.sub (integrable_const X.a)).abs
  have iY : Integrable (E Y) μ := (iy.sub (integrable_const Y.a)).abs
  have iZ : Integrable (E Z) μ := (iz.sub (integrable_const Z.a)).abs
  have iXY : Integrable (fun ω => E X ω + E Y ω) μ := iX.add iY
  have iXYZ : Integrable (fun ω => E X ω + E Y ω + E Z ω) μ := iXY.add iZ
  have iB : Integrable (fun ω => E X ω + E Y ω + E Z ω + R) μ :=
    iXYZ.add (integrable_const _)
  have bd (ω : Ω) : F ω ≤ E X ω + E Y ω + E Z ω + R :=
    DriftAudit.excess X.a Y.a Z.a (avg X ω) (avg Y ω) (avg Z ω)
      _ _ _ rx.le ry.le rz.le
  have iF : Integrable F μ := by
    refine iB.mono' mf.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F ω from le_max_right _ _)]
    exact bd ω
  refine ⟨iF, (integral_mono iF iB bd).trans ?_⟩
  rw [integral_add iXYZ (integrable_const R),integral_add iXY iZ,
    integral_add iX iY,integral_const,measureReal_univ_eq_one,one_smul]
  unfold E R
  linarith

/-- Each of j audited or archival fields can distinguish the paired observation
laws only on its own rare event. This uses a coupling, without independence.
The two inputs are honesty at the alternative and equality off the rare events. -/
theorem rareLower {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (p C γ α : ℝ) (j : ℕ) (D : Fin j → Set Ω)
    (hj : 0 < j) (ha : α < 1) (hc : 0 ≤ C) (hg : 0 ≤ γ)
    (hu : Integrable (fun ω => max (U ω) 0) μ)
    (hv : μ.real {ω | V ω < C * ((1-α)/(2*j))^(1-1/p) * γ} ≤ α)
    (he : ∀ i, μ.real (D i) ≤ (1-α)/(2*j))
    (hf : ∀ ω, (∀ i, ω ∉ D i) → U ω = V ω) :
    C * ((1-α)/(2*j))^(1-1/p) * γ * ((1-α)/2) ≤ ∫ ω, max (U ω) 0 ∂μ := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  let e := (1-α)/(2*j)
  have he0 : 0 < e := by unfold e; exact div_pos (sub_pos.mpr ha) (by positivity)
  have hsub : {ω | U ω ≠ V ω} ⊆ ⋃ i, D i := by
    intro ω hw
    by_contra hn
    exact hw (hf ω (fun i hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)))
  have ht : μ.real {ω | U ω ≠ V ω} ≤ (j:ℝ)*e := by
    calc
      _ ≤ μ.real (⋃ i, D i) := measureReal_mono hsub
      _ ≤ ∑ i, μ.real (D i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin j, e := Finset.sum_le_sum (fun i _ => he i)
      _ = _ := by simp
  have hd : 0 ≤ C * e^(1-1/p) * γ := by positivity
  have h := DriftAudit.coupled μ U V α _ _ hd hu hv ht
  have hx : (j:ℝ)*e = (1-α)/2 := by unfold e; field_simp; ring
  rw [hx,show 1-α-(1-α)/2 = (1-α)/2 by ring] at h
  exact h


/-- If the audited subset is smaller than the target array, the two effective
sample sizes in the upper bound are the audit and the archive. -/
theorem upperOrder {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (p α K : ℝ) (X Y Z : Sample μ p) (hp : 1 < p) (ha : 0 < α)
    (hx : X.K ≤ K) (hy : Y.K ≤ K) (hz : Z.K ≤ K) (hn : Z.n ≤ X.n) :
    2 * (rad X α + rad Y α + rad Z α) ≤
      4 * (6/α)^(1/p) * K * ((Z.n:ℝ)^(-(1-1/p)) + (Y.n:ℝ)^(-(1-1/p))) := by
  let c := (6/α)^(1/p)
  let a := 1-1/p
  have hc : 0 ≤ c := by unfold c; positivity
  have hk : 0 ≤ K := X.hk.le.trans hx
  have hpos : 0 < p := by linarith
  have ha0 : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  have hr (U : Sample μ p) (hU : U.K ≤ K) :
      rad U α ≤ c*K*(U.n:ℝ)^(-a) := by
    have hu : (0:ℝ) ≤ U.n := by positivity
    rw [Real.rpow_neg hu, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU hc)
        (Real.rpow_nonneg hu _)
  have hn' : (0:ℝ) < Z.n := by exact_mod_cast Z.hn
  have hxz : (X.n:ℝ)^(-a) ≤ (Z.n:ℝ)^(-a) :=
    Real.rpow_le_rpow_of_nonpos hn' (by exact_mod_cast hn) (neg_nonpos.mpr ha0)
  have hnr : 0 ≤ c*K*(Y.n:ℝ)^(-a) := by positivity
  change _ ≤ 4*c*K*((Z.n:ℝ)^(-a)+(Y.n:ℝ)^(-a))
  linarith only [hr X hx, hr Y hy, hr Z hz, hnr,
    mul_le_mul_of_nonneg_left hxz (mul_nonneg hc hk)]

/-- Combine the two null risks from rareLower. Their common worst-case bound
must dominate the sum of rates up to the displayed constant. -/
theorem lowerOrder (C γ α p W : ℝ) (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (ha : α < 1)
    (hu : C * ((1-α)/(2*k))^(1-1/p) * γ * ((1-α)/2) ≤ W)
    (hv : C * ((1-α)/(2*m))^(1-1/p) * γ * ((1-α)/2) ≤ W) :
    C * γ * ((1-α)/2)^(1-1/p) * ((1-α)/4) *
      ((k:ℝ)^(-(1-1/p)) + (m:ℝ)^(-(1-1/p))) ≤ W := by
  have h (j : ℕ) (hj : 0 < j) : ((1-α)/(2*j))^(1-1/p) =
      ((1-α)/2)^(1-1/p) * (j:ℝ)^(-(1-1/p)) := by
    have hj0 : (0:ℝ) < j := by exact_mod_cast hj
    rw [show (1-α)/(2*j) = (1-α)/2/(j:ℝ) by ring, Real.div_rpow (by linarith : 0 ≤ (1-α)/2) hj0.le,
      Real.rpow_neg hj0.le]
    ring
  rw [h k hk] at hu
  rw [h m hm] at hv
  linarith only [hu,hv]

end
end AuditBridge
