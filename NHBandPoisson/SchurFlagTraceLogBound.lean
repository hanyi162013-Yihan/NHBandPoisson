module

public import NHBandPoisson.SchurFlagCostLowerBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Trace and logarithmic determinant bounds for the Schur source cost. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace NHBandPoisson

theorem log_det_re_le_trace_re_sub_card {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (hB : B.PosDef) :
    Real.log B.det.re ≤ B.trace.re - Fintype.card I := by
  let H := hB.isHermitian
  have hD : B.det.re = ∏ i, H.eigenvalues i := by
    rw [H.det_eq_prod_eigenvalues]
    change (∏ i, ((H.eigenvalues i : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  have hT : B.trace.re = ∑ i, H.eigenvalues i := by
    rw [H.trace_eq_sum_eigenvalues]
    change (∑ i, ((H.eigenvalues i : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_sum,Complex.ofReal_re]
  rw [hD,hT,Real.log_prod (fun i _ ↦ (hB.eigenvalues_pos i).ne')]
  calc
    _ ≤ ∑ i, (H.eigenvalues i - 1) :=
      Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hB.eigenvalues_pos i)
    _ = _ := by rw [Finset.sum_sub_distrib]; simp

theorem log_det_re_sub_le_trace_mul_inv_sub_card {I : Type*} [Fintype I] [DecidableEq I]
    (B C : Matrix I I ℂ) (hB : B.PosDef) (hC : C.PosDef) :
    Real.log B.det.re - Real.log C.det.re ≤ (B*C⁻¹).trace.re - Fintype.card I := by
  obtain ⟨G,hG⟩ := exists_gram_of_posSemidef C hC.posSemidef
  have hu : IsUnit G.det := by
    have h := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
    rw [hG,Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  let D := Gᴴ⁻¹
  have hD : Function.Injective D.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr
      (by
        apply (Matrix.isUnit_iff_isUnit_det Gᴴ).mpr
        rw [Matrix.det_conjTranspose]
        exact hu.star))
  have hP : (Dᴴ*B*D).PosDef := hB.conjTranspose_mul_mul_same hD
  have hInv : D*Dᴴ = C⁻¹ := by
    unfold D
    rw [Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_conjTranspose,hG,Matrix.mul_inv_rev]
  have ht : (Dᴴ*B*D).trace = (B*C⁻¹).trace := by
    rw [Matrix.trace_mul_cycle,hInv,Matrix.trace_mul_comm]
  have hMul : (Dᴴ*B*D).det * C.det = B.det := by
    rw [Matrix.det_mul (Dᴴ*B) D,Matrix.det_mul Dᴴ B]
    have hCdet : D.det * Dᴴ.det * C.det = 1 := by
      rw [← Matrix.det_mul,hInv]
      exact C.det_nonsing_inv_mul_det ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
    calc
      _ = B.det * (D.det * Dᴴ.det * C.det) := by ring
      _ = _ := by rw [hCdet,mul_one]
  have hr (K : Matrix I I ℂ) (hK : K.PosDef) : K.det.im = 0 :=
    (Complex.pos_iff.mp hK.det_pos).2.symm
  have he := congrArg Complex.re hMul
  rw [Complex.mul_re,hr _ hP,zero_mul,sub_zero] at he
  have hcd := (Complex.pos_iff.mp hC.det_pos).1
  have hbd := (Complex.pos_iff.mp hB.det_pos).1
  have hReal : (Dᴴ*B*D).det.re = B.det.re / C.det.re := (eq_div_iff hcd.ne').mpr he
  have h := log_det_re_le_trace_re_sub_card _ hP
  rwa [hReal,Real.log_div hbd.ne' hcd.ne',ht] at h

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

def schurFlagRingFrameAction (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) : ℝ :=
  ∑ i : Fin L, (Real.log (schurFlagRingBlockCovariance d V i).det.re -
    Real.log (schurFlagRingBlockMass d V i).det.re)

set_option maxHeartbeats 1500000 in
theorem schurFlagRingSchurCost_lower_bound_frameAction
    (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (q : ℝ) (hq : 0 < q) (hA : Complex.normSq A.det = q^k)
    (hT : ∀ i, (schurFlagRingBlockMass d V i).PosDef)
    (hC : ∀ i, (schurFlagRingBlockCovariance d V i).PosDef) :
    (k : ℝ) * L * q - q * schurFlagRingFrameAction d V ≤ schurFlagRingSchurCost d V A := by
  let T (i : Fin L) := schurFlagRingBlockMass d V i
  let C (i : Fin L) := schurFlagRingBlockCovariance d V i
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (fun h ↦ by
    rw [h, map_zero] at hA
    exact (pow_pos hq k).ne' hA.symm)
  have hInj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hu)
  let B (i : Fin L) := (↑q⁻¹ : ℂ) • (Aᴴ*T i*A)
  have hB (i : Fin L) : (B i).PosDef :=
    ((hT i).conjTranspose_mul_mul_same hInj).smul
      (Complex.pos_iff.mpr ⟨inv_pos.mpr hq,rfl⟩)
  have hDet (i : Fin L) : (B i).det = (T i).det := by
    unfold B
    rw [Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,Matrix.det_mul,
      Matrix.det_conjTranspose,Complex.star_def]
    have hNorm : conj A.det * A.det = ((q : ℂ)^k) := by
      rw [mul_comm,Complex.mul_conj,hA,Complex.ofReal_pow]
    calc
      _ = (↑q⁻¹ : ℂ)^k * (conj A.det * A.det) * (T i).det := by ring
      _ = _ := by
        rw [hNorm,← mul_pow,← Complex.ofReal_mul,inv_mul_cancel₀ hq.ne',
          Complex.ofReal_one,one_pow,one_mul]
  have hSite (i : Fin L) :
      (k : ℝ) * q - q * (Real.log (C i).det.re - Real.log (T i).det.re) ≤
        (Aᴴ*T i*A*(C i)⁻¹).trace.re := by
    have h := log_det_re_sub_le_trace_mul_inv_sub_card _ _ (hB i) (hC i)
    rw [hDet i,Fintype.card_fin] at h
    have hTrace : ((B i)*(C i)⁻¹).trace.re = q⁻¹ * (Aᴴ*T i*A*(C i)⁻¹).trace.re := by
      unfold B
      rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [hTrace] at h
    have hh := mul_le_mul_of_nonneg_left h hq.le
    rw [mul_sub,mul_sub,← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul] at hh
    linarith only [hh]
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hSite i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum _ (fun i ↦
    Real.log (C i).det.re - Real.log (T i).det.re) q] at hSum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  rw [show (L : ℝ) * ((k : ℝ) * q) = (k : ℝ) * L * q by ring] at hSum
  simpa only [schurFlagRingSchurCost,schurFlagRingFrameAction,T,C,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hSum

end NHBandPoisson
