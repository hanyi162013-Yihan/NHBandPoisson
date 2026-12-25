module

public import NHBandPoisson.CrossoverPhysicalClippedReferenceComparison
public import NHBandPoisson.CrossoverSpatialRegularInverses
public import NHBandPoisson.CrossoverSpatialAngularDefectBudget
public import NHBandPoisson.GinibreRingRadialReplacement

/-! On regular sites the spatial perturbation can be bounded while
keeping the full angular determinant at its original power. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 2400000 in
theorem norm_ginibreRingSpatialOrdinary_pow_le_intact_weight
    (hL : 3 ≤ l + 1) (n : ℕ) (z : F → ℂ) (R : J → M) (Y : J → ComplexUnitary F) (i : J)
    {e : ℝ} (he : 0 ≤ e) (hz : ∀ a, ‖z a‖ ≤ e) (hR : (R i).PosSemidef)
    (hRadius : ‖R i - 1‖ ≤ 1 / 2)
    (hPrev : ‖(Y ((finRotate (l + 1)).symm i)).val - (Y i).val‖ ≤ 3 / 4)
    (hNext : ‖(Y (finRotate (l + 1) i)).val - (Y i).val‖ ≤ 3 / 4) :
    ‖ginibreRingOrdinaryRedistributedFactor z R Y i‖ ^ n ≤
      (R i).det.re ^ n * ‖(ginibreRingRadialAngularFactor Y i).det‖ ^ n *
        Real.exp (4 * (k + 1 : ℝ)^2 * ((n : ℝ) * e^2)) := by
  obtain ⟨hA, hInvA, _⟩ := isUnit_det_and_norm_ginibreRingAngularLower_inv_sub_le hL Y i le_rfl hPrev hNext
  obtain ⟨hD, hInvD, _⟩ := isUnit_det_and_norm_inv_sub_inv_le_of_half_perturbation (1 : M) (R i)
    (by simp) (by simpa using hRadius)
  have hInvR : ‖(R i)⁻¹‖ ≤ 2 := by simpa using hInvD
  let Z := Matrix.diagonal z
  let B := ginibreRingRadialShift z Y i
  let A := ginibreRingAngularLower Y i
  have hZ : ‖Z‖ ≤ e := by
    rw [show Z = Matrix.diagonal z from rfl, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg he).mpr hz
  have hZ' : ‖Zᴴ‖ ≤ e := (Matrix.l2_opNorm_conjTranspose Z).trans_le hZ
  have hB : ‖B‖ ≤ 2 * e^2 := by
    change ‖Z * A⁻¹ * Zᴴ * ((Y i)⁻¹).val‖ ≤ _
    rw [CStarRing.norm_mul_coe_unitary]
    calc
      _ ≤ ‖Z‖ * ‖A⁻¹‖ * ‖Zᴴ‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (e * 2) * e := mul_le_mul
        (mul_le_mul hZ hInvA (norm_nonneg _) he) hZ' (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hEntry : (∑ a : F, ∑ b : F, ‖B a b‖) ≤ (k + 1 : ℝ)^2 * (2 * e^2) := by
    calc
      _ ≤ ∑ _a : F, ∑ _b : F, 2 * e^2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          (norm_entry_le_ginibreL2OperatorNorm B a b).trans hB
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hRatio : ‖(R i + B).det / (R i).det‖ ≤ Real.exp (4 * (k + 1 : ℝ)^2 * e^2) := by
    refine (norm_det_ratio_le_exp_row_sum (R i) B hD hInvR).trans (Real.exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_left hEntry (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hPow := pow_le_pow_left₀ (norm_nonneg _) hRatio n
  rw [← Real.exp_nat_mul] at hPow
  have hAbs : ‖(R i).det‖ = (R i).det.re := by
    have h := Complex.nonneg_iff.mp hR.det_nonneg
    have hReal : (R i).det = ((R i).det.re : ℂ) := Complex.ext (by simp) (by simpa using h.2.symm)
    calc
      _ = ‖((R i).det.re : ℂ)‖ := congrArg norm hReal
      _ = _ := by rw [Complex.norm_real, Real.norm_of_nonneg h.1]
  rw [ginibreRingOrdinaryRedistributedFactor_eq_radialShift z R Y i hA, norm_mul, mul_pow]
  have hFact : (R i + B).det = ((R i + B).det / (R i).det) * (R i).det := (div_mul_cancel₀ _ hD.ne_zero).symm
  change ‖(ginibreRingRadialAngularFactor Y i).det‖ ^ n * ‖(R i + B).det‖ ^ n ≤ _
  rw [hFact, norm_mul, mul_pow, hAbs]
  calc
    _ ≤ ‖(ginibreRingRadialAngularFactor Y i).det‖ ^ n *
        (Real.exp ((n : ℝ) * (4 * (k + 1 : ℝ)^2 * e^2)) * (R i).det.re ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (pow_nonneg (hAbs ▸ norm_nonneg _) _)) (by positivity)
    _ = _ := by rw [show (n : ℝ) * (4 * (k + 1 : ℝ)^2 * e^2) = 4 * (k + 1 : ℝ)^2 * ((n : ℝ) * e^2) by ring]; ring

private theorem det_re_le_add_scalar_of_posSemidef (R : M) (hR : R.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) : R.det.re ≤ (R + (s : ℂ) • (1 : M)).det.re := by
  classical
  rw [show (s : ℂ) • (1 : M) = Matrix.diagonal (fun _ => (s : ℂ)) by
      ext i j
      by_cases h : i = j
      · subst j; simp
      · simp [Matrix.smul_apply, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h],
    det_add_diagonal_eq_sum_principal, Complex.re_sum]
  let f (S : Finset F) := ((∏ _i ∈ Sᶜ, (s : ℂ)) *
      (R.submatrix (Subtype.val : S → F) Subtype.val).det).re
  have hFull : f Finset.univ = R.det.re := by
    let e : (Finset.univ : Finset F) ≃ F :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := Matrix.det_submatrix_equiv_self e R
    simpa only [f, Finset.compl_univ, Finset.prod_empty, one_mul, e, Equiv.coe_fn_mk] using congrArg Complex.re h
  rw [← hFull]
  apply Finset.single_le_sum (f := f) _ (Finset.mem_univ _)
  intro S _
  apply (Complex.nonneg_iff.mp ?_).1
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Complex.nonneg_iff.mpr ⟨hs, rfl⟩)
    (hR.submatrix (fun i : S => i.val)).det_nonneg

open Classical in
noncomputable def crossoverOrdinaryIntactAngularWeight (D : Finset J) (n : ℕ) (c : ℝ)
    (Y : J → ComplexUnitary F) : ℝ :=
  ∏ i, if i ∈ D then Real.exp (-c * (n : ℝ) * ginibreRingAngularGap Y i)
    else ‖(ginibreRingRadialAngularFactor Y i).det‖ ^ n

theorem crossoverOrdinaryIntactAngularWeight_nonneg (D : Finset J) (n : ℕ) (c : ℝ)
    (Y : J → ComplexUnitary F) : 0 ≤ crossoverOrdinaryIntactAngularWeight D n c Y :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> positivity

set_option maxHeartbeats 4000000 in
theorem norm_prod_ginibreRingSpatialOrdinary_le_with_intact_angular_weight
    (hL : 3 ≤ l + 1) (n : ℕ) (z : J → F → ℂ) (R : J → M) (Y : J → ComplexUnitary F)
    (S D : Finset J) (hSD : S ⊆ D) {e δ qMax c : ℝ}
    (he : 0 ≤ e) (hz : ∀ i j, ‖z i j‖ ≤ e) (hδ : 0 < δ) (heq : e^2 ≤ qMax)
    (hR : ∀ i, (R i).PosSemidef)
    (hCone : ∀ i ∉ S, (R i - (δ : ℂ) • (1 : M)).PosSemidef)
    (hRegular : ∀ i ∉ D, ‖R i - 1‖ ≤ 1 / 2 ∧
      ‖(Y ((finRotate (l + 1)).symm i)).val - (Y i).val‖ ≤ 3 / 4 ∧
      ‖(Y (finRotate (l + 1) i)).val - (Y i).val‖ ≤ 3 / 4)
    (hc : 0 ≤ c) (hc₀ : c ≤ (δ / (δ + qMax)) ^ (k + 1) *
      Real.exp (-(8 * (k + 1 : ℝ)^2) / 18) / 18) :
    ‖∏ i, (ginibreRingOrdinaryRedistributedFactor (z i) R Y i) ^ n‖ ≤
      (∏ i, (R i + ((e^2 : ℝ) : ℂ) • (1 : M)).det.re ^ n) *
        crossoverOrdinaryIntactAngularWeight D n c Y *
        Real.exp (4 * (k + 1 : ℝ)^2 * ((l + 1 : ℝ) * n * e^2)) *
        (Real.exp (c * (n : ℝ) * (8 * (k + 1 : ℝ)^2))) ^ S.card := by
  classical
  let A (i : J) := (R i + ((e^2 : ℝ) : ℂ) • (1 : M)).det.re ^ n
  let B (i : J) := if i ∈ D then Real.exp (-c * (n : ℝ) * ginibreRingAngularGap Y i)
    else ‖(ginibreRingRadialAngularFactor Y i).det‖ ^ n
  let E := Real.exp (4 * (k + 1 : ℝ)^2 * ((n : ℝ) * e^2))
  let P := Real.exp (c * (n : ℝ) * (8 * (k + 1 : ℝ)^2))
  let Q (i : J) := if i ∈ S then P else 1
  have hP : 1 ≤ P := Real.one_le_exp (by positivity)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hA (i : J) : 0 ≤ A i := pow_nonneg (Complex.nonneg_iff.mp
    ((hR i).add (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg e, rfl⟩))).det_nonneg).1 _
  have hLocal (i : J) : ‖ginibreRingOrdinaryRedistributedFactor (z i) R Y i‖ ^ n ≤ A i * B i * E * Q i := by
    by_cases hi : i ∈ D
    · rw [show B i = Real.exp (-c * (n : ℝ) * ginibreRingAngularGap Y i) from ite_eq_left hi]
      by_cases hiS : i ∈ S
      · rw [show Q i = P from ite_eq_left hiS]
        have hGap := ginibreRingAngularGap_range Y i
        have hcP : 1 ≤ Real.exp (-c * (n : ℝ) * ginibreRingAngularGap Y i) * P := by
          rw [show P = Real.exp _ from rfl, ← Real.exp_add]
          apply Real.one_le_exp
          have hGap' : ginibreRingAngularGap Y i ≤ 8 * (k + 1 : ℝ)^2 := by
            simpa only [Nat.cast_add, Nat.cast_one] using hGap.2
          rw [show -c * (n : ℝ) * ginibreRingAngularGap Y i + c * (n : ℝ) * (8 * (k + 1 : ℝ)^2) =
            (c * (n : ℝ)) * (8 * (k + 1 : ℝ)^2 - ginibreRingAngularGap Y i) by ring]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr hGap')
        have hLoss : 0 ≤ (1 - Real.exp (-ginibreRingAngularGap Y i / 18)) * (R i).det.re :=
          mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hGap.1])))
            (Complex.nonneg_iff.mp (hR i).det_nonneg).1
        have hAligned := (norm_det_ginibreRingOrdinary_redistributed_le hL (z i) R Y i (hR i) he (hz i))
        change ‖ginibreRingOrdinaryRedistributedFactor (z i) R Y i‖ ≤ _ at hAligned
        refine (pow_le_pow_left₀ (norm_nonneg _) (hAligned.trans (sub_le_self _ hLoss)) n).trans ?_
        calc
          A i ≤ A i * (Real.exp (-c * (n : ℝ) * ginibreRingAngularGap Y i) * P) :=
            le_mul_of_one_le_right (hA i) hcP
          _ ≤ _ := by
            rw [show A i * Real.exp (-c * (n : ℝ) * ginibreRingAngularGap Y i) * E * P =
              (A i * (Real.exp (-c * (n : ℝ) * ginibreRingAngularGap Y i) * P)) * E by ring]
            exact le_mul_of_one_le_right (mul_nonneg (hA i) (mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans hP))) hE
      · rw [show Q i = 1 from ite_eq_right hiS, mul_one]
        have hBound := ginibreRingOrdinary_pow_le_aligned_mul_exp_on_cone hL n (z i) R Y i (hR i) he
          (hz i) hδ heq (hCone i hiS)
        have hExp : Real.exp (-((δ / (δ + qMax)) ^ (k + 1) *
              Real.exp (-(8 * (k + 1 : ℝ)^2) / 18) / 18) * (n : ℝ) * ginibreRingAngularGap Y i) ≤
            Real.exp (-c * (n : ℝ) * ginibreRingAngularGap Y i) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc₀) (Nat.cast_nonneg _))
            (ginibreRingAngularGap_range Y i).1)
        simp only [Nat.cast_add, Nat.cast_one] at hBound
        refine hBound.trans ((mul_le_mul_of_nonneg_left hExp (hA i)).trans ?_)
        exact le_mul_of_one_le_right (mul_nonneg (hA i) (Real.exp_nonneg _)) hE
    · obtain ⟨hNear, hPrev, hNext⟩ := hRegular i hi
      rw [show B i = _ from ite_eq_right hi, show Q i = 1 from ite_eq_right (fun h => hi (hSD h)), mul_one]
      refine (norm_ginibreRingSpatialOrdinary_pow_le_intact_weight hL n (z i) R Y i he (hz i)
        (hR i) hNear hPrev hNext).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Complex.nonneg_iff.mp (hR i).det_nonneg).1
          (det_re_le_add_scalar_of_posSemidef (R i) (hR i) (sq_nonneg e)) n) (by positivity)) (Real.exp_nonneg _)
  rw [norm_prod]
  simp only [norm_pow]
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hLocal i)).trans_eq ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hQ : (∏ i, Q i) = P ^ S.card := by
    simp only [Q, ← Finset.prod_filter, show Finset.univ.filter (· ∈ S) = S by ext i; simp, Finset.prod_const]
  rw [hQ, show E ^ (l + 1) = Real.exp (4 * (k + 1 : ℝ)^2 * ((l + 1 : ℝ) * n * e^2)) by
    rw [show E = Real.exp _ from rfl, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]; congr 1; ring]
  rfl

end NHBandPoisson
