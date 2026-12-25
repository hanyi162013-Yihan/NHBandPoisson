module

public import NHBandPoisson.Profile
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Field

/-! The passage from the finite estimate of Section 2.4 to Theorem 1.1. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

noncomputable def logMassScale (C : ℝ) (W L : ℕ) : ℝ :=
  let N : ℝ := (W * L : ℕ)
  C * (Real.sqrt (N * Real.log N) / (W : ℝ))

/-- A profile scale that allows a quadratic error in the small-width parameter. -/
noncomputable def logMassScaleWithQuadratic (a C : ℝ) (W L : ℕ) : ℝ :=
  let N : ℝ := (W * L : ℕ)
  let t := Real.sqrt (N * Real.log N) / (W : ℝ)
  C * (t + a * t ^ 2)

@[simp] theorem logMassScaleWithQuadratic_zero (C : ℝ) (W L : ℕ) :
    logMassScaleWithQuadratic 0 C W L = logMassScale C W L := by
  simp [logMassScaleWithQuadratic, logMassScale]

noncomputable def coordinateScale (C : ℝ) (W L : ℕ) : ℝ :=
  C * Real.log ((W * L : ℕ) : ℝ) / (W : ℝ)

/-- Finite probabilistic input for Theorem 1.1, after counting bulk right
eigenvectors. The exponent here is the exponent for the entire matrix event. -/
def FiniteBulkProfileEstimateWithQuadratic (a : ℝ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → δ < 1 → 0 < D →
    ∃ (C : ℝ) (W₀ : ℕ), 0 < C ∧
      ∀ W L : ℕ, W₀ ≤ W → 1 ≤ W → 4 ≤ L → L ≤ W →
        matrixLaw W L (profileRightBad δ (logMassScaleWithQuadratic a C W L) (coordinateScale C W L)) ≤
          ENNReal.ofReal (((W * L : ℕ) : ℝ) ^ (-D))

/-- The finite profile estimate at the scale stated in the paper. -/
def FiniteBulkProfileEstimate : Prop :=
  ∀ δ D : ℝ, 0 < δ → δ < 1 → 0 < D →
    ∃ (C : ℝ) (W₀ : ℕ), 0 < C ∧
      ∀ W L : ℕ, W₀ ≤ W → 1 ≤ W → 4 ≤ L → L ≤ W →
        matrixLaw W L (profileRightBad δ (logMassScale C W L) (coordinateScale C W L)) ≤
          ENNReal.ofReal (((W * L : ℕ) : ℝ) ^ (-D))

private theorem eventually_quadraticScale_le_log {W L : ℕ → ℕ} {a C ε : ℝ}
    (hN : Tendsto (fun n ↦ ((W n * L n : ℕ) : ℝ)) atTop atTop)
    (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 < L n) (hC : 0 < C) (hε : 0 < ε)
    (hwide : Tendsto (fun n ↦ (W n : ℝ) / Real.sqrt ((W n * L n : ℕ) : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, logMassScaleWithQuadratic a C (W n) (L n) ≤
      Real.log ((W n * L n : ℕ) : ℝ) * ε := by
  let N (n : ℕ) : ℝ := ((W n * L n : ℕ) : ℝ)
  have hlog := Real.tendsto_log_atTop.comp hN
  have hinv : Tendsto (fun n ↦ Real.sqrt (N n) / (W n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div, N] using (tendsto_inv_atTop_zero.comp hwide)
  have hsq := (hinv.pow 2).const_mul (C * a)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hsq
  have hsmall : ∀ᶠ n in atTop, C * a * (Real.sqrt (N n) / (W n : ℝ)) ^ 2 ≤ ε / 2 :=
    (hsq.eventually (gt_mem_nhds (half_pos hε))).mono fun _ h ↦ le_of_lt h
  filter_upwards [(tendsto_atTop.1 hwide) 1, (tendsto_atTop.1 hlog) ((C / (ε / 2)) ^ 2),
    hsmall] with n hw hl hsm
  have hNpos : 0 < N n := Nat.cast_pos.mpr (Nat.mul_pos (hW n) (hL n))
  have hWpos : 0 < (W n : ℝ) := Nat.cast_pos.mpr (hW n)
  have hn : Real.sqrt (N n) ≤ (W n : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ (Real.sqrt_pos_of_pos hNpos)).1 hw
  change (C / (ε / 2)) ^ 2 ≤ Real.log (N n) at hl
  have hp : 0 ≤ Real.log (N n) := (sq_nonneg _).trans hl
  let t := Real.sqrt (N n * Real.log (N n)) / (W n : ℝ)
  have ht : t ≤ Real.sqrt (Real.log (N n)) := by
    unfold t
    rw [Real.sqrt_mul hNpos.le]
    exact (div_le_iff₀ hWpos).2 (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (Real.log (N n))))
  have hC' : C ≤ ε / 2 * Real.sqrt (Real.log (N n)) := by
    simpa only [mul_comm] using (div_le_iff₀ (half_pos hε)).1 (Real.le_sqrt_of_sq_le hl)
  have hbase : C * t ≤ Real.log (N n) * (ε / 2) := by
    calc
      _ ≤ C * Real.sqrt (Real.log (N n)) := mul_le_mul_of_nonneg_left ht hC.le
      _ ≤ (ε / 2 * Real.sqrt (Real.log (N n))) * Real.sqrt (Real.log (N n)) :=
        mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hp, mul_comm]
  have htsq : t ^ 2 = (Real.sqrt (N n) / (W n : ℝ)) ^ 2 * Real.log (N n) := by
    unfold t
    rw [Real.sqrt_mul hNpos.le, div_pow, mul_pow, Real.sq_sqrt hp, div_pow]
    ring
  have herror : C * a * t ^ 2 ≤ Real.log (N n) * (ε / 2) := by
    rw [htsq, ← mul_assoc, mul_comm (Real.log (N n))]
    exact mul_le_mul_of_nonneg_right hsm hp
  change C * (t + a * t ^ 2) ≤ _
  nlinarith only [hbase, herror]

private theorem eventually_sup_of_profile {W L : ℕ → ℕ} {a C ε : ℝ}
    (hN : Tendsto (fun n ↦ ((W n * L n : ℕ) : ℝ)) atTop atTop)
    (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 < L n) (hC : 0 < C) (hε : 0 < ε)
    (hwide : Tendsto (fun n ↦ (W n : ℝ) / Real.sqrt ((W n * L n : ℕ) : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ v : BandVector (W n) (L n), totalMass v = 1 →
      FlatLogMass v (logMassScaleWithQuadratic a C (W n) (L n)) →
      (∀ i : Site (W n) (L n), ‖v i‖ ^ 2 ≤ coordinateScale C (W n) (L n) * blockMass v i.1) →
      ‖v‖ ≤ ((W n * L n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  have hlog := Real.tendsto_log_atTop.comp hN
  have hslow := ((isLittleO_log_rpow_atTop hε).const_mul_left C).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_quadraticScale_le_log (a := a) hN hW hL hC hε hwide,
    (tendsto_atTop.1 hlog) 0, hN.eventually hslow] with n hscale hlog_nonneg hslow_n
  set N : ℝ := ((W n * L n : ℕ) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos (hW n) (hL n))
  have hWpos : 0 < (W n : ℝ) := Nat.cast_pos.mpr (hW n)
  have hexp : Real.exp (logMassScaleWithQuadratic a C (W n) (L n)) ≤ N ^ ε := by
    rw [Real.rpow_def_of_pos hNpos, Real.exp_le_exp]
    exact hscale
  have hlog_le : C * Real.log N ≤ N ^ ε := by
    have hcn : 0 ≤ C * Real.log N := mul_nonneg hC.le hlog_nonneg
    have hnp : 0 ≤ N ^ ε := Real.rpow_nonneg hNpos.le _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hcn, abs_of_nonneg hnp, one_mul] using hslow_n
  have hq : 0 ≤ coordinateScale C (W n) (L n) :=
    div_nonneg (mul_nonneg hC.le hlog_nonneg) hWpos.le
  intro v hv hflat hcoord
  apply (sq_le_sq₀ (norm_nonneg v) (Real.rpow_nonneg hNpos.le _)).1
  calc
    ‖v‖ ^ 2 ≤ coordinateScale C (W n) (L n) *
        (Real.exp (logMassScaleWithQuadratic a C (W n) (L n)) / (L n : ℝ)) :=
      supNorm_sq_le_of_flatLogMass hv hflat (hL n) hq hcoord
    _ = C * Real.log N * Real.exp (logMassScaleWithQuadratic a C (W n) (L n)) / N := by
      have hsize : N = (W n : ℝ) * (L n : ℝ) := Nat.cast_mul _ _
      change (C * Real.log N / (W n : ℝ)) * (_ / (L n : ℝ)) = _
      rw [div_mul_div_comm, ← hsize]
    _ ≤ N ^ ε * N ^ ε / N := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hlog_le hexp (Real.exp_nonneg _) (Real.rpow_nonneg hNpos.le _)) hNpos.le
    _ = (N ^ (-(1 / 2 : ℝ) + ε)) ^ 2 := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_mul_natCast hNpos.le]
      rw [← Real.rpow_sub_one hNpos.ne']
      congr 1
      norm_num
      ring

private theorem eventually_mass_of_profile {W L : ℕ → ℕ} {a C ε : ℝ}
    (hε : 0 < ε)
    (hlog : ∀ᶠ n in atTop, 1 ≤ Real.log ((W n * L n : ℕ) : ℝ))
    (hstrong : Tendsto (fun n ↦ (W n : ℝ) ^ 2 /
      (((W n * L n : ℕ) : ℝ) * Real.log ((W n * L n : ℕ) : ℝ))) atTop atTop) :
    ∀ᶠ n in atTop, Real.exp (logMassScaleWithQuadratic a C (W n) (L n)) - 1 ≤ ε := by
  let N (n : ℕ) : ℝ := ((W n * L n : ℕ) : ℝ)
  let r (n : ℕ) := Real.sqrt (N n * Real.log (N n)) / (W n : ℝ)
  have hinv := (tendsto_inv_atTop_zero.comp hstrong).sqrt
  have hr : Tendsto r atTop (𝓝 0) := by
    rw [Real.sqrt_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [hlog] with n hlog_n
    have hprod : 0 ≤ N n * Real.log (N n) :=
      mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hlog_n)
    change Real.sqrt (((W n : ℝ) ^ 2 / (N n * Real.log (N n)))⁻¹) = r n
    rw [inv_div, Real.sqrt_div hprod, Real.sqrt_sq (Nat.cast_nonneg _)]
  have ht := (hr.add ((hr.pow 2).const_mul a)).const_mul C
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at ht
  have hq : Tendsto (fun n ↦ logMassScaleWithQuadratic a C (W n) (L n)) atTop (𝓝 0) := ht
  have he := (Real.continuous_exp.continuousAt.tendsto.comp hq).sub_const 1
  rw [Real.exp_zero, sub_self] at he
  exact (he.eventually (gt_mem_nhds hε)).mono fun _ hn ↦ le_of_lt hn

/-- A quadratic correction to the finite mass-range estimate is compatible
with both asymptotic conclusions of Theorem 1.1. -/
theorem theorem1_1_of_finiteBulkProfileEstimateWithQuadratic (a : ℝ)
    (hprofile : FiniteBulkProfileEstimateWithQuadratic a) : Theorem1_1 := by
  intro W L δ D hW hL hN hδ₀ hδ₁ hD
  obtain ⟨C, W₀, hC, hprofile⟩ := hprofile δ D hδ₀ hδ₁ hD
  let N : ℕ → ℝ := fun n ↦ ((W n * L n : ℕ) : ℝ)
  have hWr (n : ℕ) : 0 < (W n : ℝ) := Nat.cast_pos.mpr (hW n)
  have hLpos (n : ℕ) : 0 < L n := (by omega : 0 < 4).trans_le (hL n)
  have hNpos (n : ℕ) : 0 < N n := Nat.cast_pos.mpr (Nat.mul_pos (hW n) (hLpos n))
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlog : ∀ᶠ n in atTop, 1 ≤ Real.log (N n) :=
    (tendsto_atTop.1 (Real.tendsto_log_atTop.comp hNr)) 1
  have hfinite (hwide : ∀ᶠ n in atTop, Real.sqrt (N n) ≤ (W n : ℝ)) :
      ∀ᶠ n in atTop, matrixLaw (W n) (L n)
        (profileRightBad δ (logMassScaleWithQuadratic a C (W n) (L n)) (coordinateScale C (W n) (L n))) ≤
          ENNReal.ofReal (N n ^ (-D)) := by
    filter_upwards [hwide, (tendsto_atTop.1 hN) (W₀ * W₀)] with n hw hn
    have hsq : N n ≤ (W n : ℝ) ^ 2 := (Real.sqrt_le_left (hWr n).le).1 hw
    have hnat : W n * L n ≤ W n * W n := by
      have hsq' : ((W n * L n : ℕ) : ℝ) ≤ (W n : ℝ) * (W n : ℝ) := by
        simpa only [N, pow_two] using hsq
      exact_mod_cast hsq'
    exact hprofile (W n) (L n)
      (Nat.mul_self_le_mul_self_iff.1 (hn.trans hnat)) (hW n) (hL n)
      (Nat.le_of_mul_le_mul_left hnat (hW n))
  have htransfer {n : ℕ} {t : ℝ} {observable : BandVector (W n) (L n) → ℝ}
      (ho : Continuous observable)
      (hn : matrixLaw (W n) (L n)
        (profileRightBad δ (logMassScaleWithQuadratic a C (W n) (L n)) (coordinateScale C (W n) (L n))) ≤
          ENNReal.ofReal (N n ^ (-D)))
      (hcontrol : ∀ v : BandVector (W n) (L n), totalMass v = 1 →
        FlatLogMass v (logMassScaleWithQuadratic a C (W n) (L n)) →
        (∀ i : Site (W n) (L n), ‖v i‖ ^ 2 ≤ coordinateScale C (W n) (L n) * blockMass v i.1) →
        observable v ≤ t) :
      matrixLaw (W n) (L n) (bad δ observable t) ≤ ENNReal.ofReal (2 * N n ^ (-D)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact (measure_bad_le_twice_profileRightBad ho hcontrol).trans
      (mul_le_mul_of_nonneg_left hn zero_le)
  constructor
  · intro hwide ε hε
    have hw : ∀ᶠ n in atTop, Real.sqrt (N n) ≤ (W n : ℝ) :=
      ((tendsto_atTop.1 hwide) 1).mono fun n hn ↦ by
        simpa only [one_mul] using (le_div_iff₀ (Real.sqrt_pos_of_pos (hNpos n))).1 hn
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [hfinite hw, eventually_sup_of_profile (a := a) hNr hW hLpos hC hε hwide] with n hn hs
    exact htransfer continuous_norm hn hs
  · intro hstrong ε hε
    have hwide : Tendsto (fun n ↦ (W n : ℝ) / Real.sqrt (N n)) atTop atTop := by
      apply tendsto_atTop.2
      intro t
      let b := max t 0
      have hb : 0 ≤ b := le_max_right _ _
      filter_upwards [hlog, (tendsto_atTop.1 hstrong) (b ^ 2)] with n hlog_n hn
      have hprod : 0 < N n * Real.log (N n) :=
        mul_pos (hNpos n) (zero_lt_one.trans_le hlog_n)
      have hsq : b ^ 2 * (N n * Real.log (N n)) ≤ (W n : ℝ) ^ 2 :=
        (le_div_iff₀ hprod).1 hn
      have hbase : b ^ 2 * N n ≤ (W n : ℝ) ^ 2 := by
        refine le_trans ?_ hsq
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hlog_n
      have hb' : b ≤ (W n : ℝ) / Real.sqrt (N n) := by
        apply (le_div_iff₀ (Real.sqrt_pos_of_pos (hNpos n))).2
        apply (sq_le_sq₀ (mul_nonneg hb (Real.sqrt_nonneg _)) (hWr n).le).1
        rw [mul_pow, Real.sq_sqrt (hNpos n).le]
        exact hbase
      exact (le_max_left t 0).trans hb'
    have hw : ∀ᶠ n in atTop, Real.sqrt (N n) ≤ (W n : ℝ) :=
      ((tendsto_atTop.1 hwide) 1).mono fun n hn ↦ by
        simpa only [one_mul] using (le_div_iff₀ (Real.sqrt_pos_of_pos (hNpos n))).1 hn
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [hfinite hw, eventually_sup_of_profile (a := a) hNr hW hLpos hC hε hwide,
      eventually_mass_of_profile (a := a) (C := C) hε hlog hstrong] with n hn hs hm
    apply htransfer ((continuous_norm.sub continuous_const).max
      (continuous_relativeBlockError.sub continuous_const)) hn
    intro v hv hflat hcoord
    exact max_le (sub_nonpos.mpr (hs v hv hflat hcoord))
      (sub_nonpos.mpr ((relativeBlockError_le_of_flatLogMass hv hflat (hLpos n)).trans hm))

/-- Derive Theorem 1.1 from the finite estimate at the scale stated in the paper. -/
theorem theorem1_1_of_finiteBulkProfileEstimate
    (hprofile : FiniteBulkProfileEstimate) : Theorem1_1 := by
  apply theorem1_1_of_finiteBulkProfileEstimateWithQuadratic 0
  simpa only [FiniteBulkProfileEstimateWithQuadratic, FiniteBulkProfileEstimate,
    logMassScaleWithQuadratic_zero] using hprofile

end NHBandPoisson
