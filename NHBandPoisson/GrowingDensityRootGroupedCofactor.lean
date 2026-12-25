module

public import NHBandPoisson.GrowingDensityRootNormalizedMoments
public import NHBandPoisson.OpenCofactorReferenceMixture
public import NHBandPoisson.OpenCofactorNormalization

/-! The grouped cofactor formula is independent of the aligned input
anchor after the amplitude determinant factor is included. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The adjugate columns scale with any nonzero kernel vector. This
identity also applies when the adjugate itself vanishes. -/
theorem adjugate_apply_mul_kernelCoord (R : BandMatrix W (n+1))
    (v : BandVector W (n+1)) (hR : R*ᵥv=0) (i j d : Site W (n+1)) (hj : v j≠0) :
    R.adjugate i d*v j=R.adjugate j d*v i := by
  let p : BandVector W (n+1) := Pi.single i 1
  let q : BandVector W (n+1) := Pi.single j 1
  let w := v j • p+(-v i) • q
  have hw : w ⬝ᵥ v=0 := by
    unfold w p q
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,single_dotProduct,single_dotProduct]
    simp only [one_mul,smul_eq_mul]
    ring
  have hDet : (R.updateRow d w).det=0 := by
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (v:=v) (i:=j) _ (mem_nonZeroDivisors_iff_ne_zero.mpr hj)
    rw [Matrix.updateRow_mulVec,hR,hw]
    ext x
    by_cases hx : x=d <;> simp [hx]
  change (R.updateRow d (v j • p+(-v i) • q)).det=0 at hDet
  rw [Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul] at hDet
  change v j*(R.updateRow d (Pi.single i 1)).det+
    (-v i)*(R.updateRow d (Pi.single j 1)).det=0 at hDet
  rw [← Matrix.adjugate_apply,← Matrix.adjugate_apply] at hDet
  linear_combination hDet

theorem norm_growingDensityRootNormalizedCofactor_sq_eq_terminal (R : BandMatrix W (n+1))
    (r : Fin (n+1)) (a d : Fin W) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b)
    (hR : R*ᵥalignedVector a μ=0) :
    ‖(R*growingDensityRootNormalizedBasis r a μ).adjugate (r,a) (r,d)‖^2 =
      ‖(R*openPathAmplitudeBasis a μ*openKernelStandardize a).adjugate (Fin.last n,a) (r,d)‖^2 := by
  let v := alignedVector a μ
  let i : Site W (n+1) := (r,a)
  let j : Site W (n+1) := (Fin.last n,a)
  let k : Site W (n+1) := (r,d)
  have hj : v j≠0 := by
    simp [v,j,alignedVector,Complex.ofReal_ne_zero,(Real.sqrt_pos.2 (hμ _)).ne']
  have hMass (b : Fin (n+1)) : ‖v (b,a)‖^2=μ b := by
    simp [v,alignedVector,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hμ b).le]
  have hNorm := congrArg (fun z : ℂ ↦ ‖z‖^2) (adjugate_apply_mul_kernelCoord R v hR i j k hj)
  simp only [norm_mul,mul_pow] at hNorm
  change ‖R.adjugate i k‖^2*‖v (Fin.last n,a)‖^2=‖R.adjugate j k‖^2*‖v (r,a)‖^2 at hNorm
  rw [hMass,hMass] at hNorm
  let P := ∏ e : Fin n,μ (r.succAbove e)
  let Q := ∏ e : Fin n,μ e.castSucc
  have hProd : μ r*P=μ (Fin.last n)*Q := by
    rw [← Fin.prod_univ_succAbove μ r]
    simpa only [Q,mul_comm (μ (Fin.last n))] using Fin.prod_univ_castSucc μ
  have hEqual : P*‖R.adjugate i k‖^2=Q*‖R.adjugate j k‖^2 := by
    apply mul_left_cancel₀ (hμ (Fin.last n)).ne'
    calc
      _ = P*(‖R.adjugate i k‖^2*μ (Fin.last n)) := by ring
      _ = (μ r*P)*‖R.adjugate j k‖^2 := by rw [hNorm]; ring
      _ = _ := by rw [hProd]; ring
  have hCard : Fintype.card (DeletedSite i)=Fintype.card (DeletedSite j) := by
    simp [DeletedSite,Fintype.card_subtype_compl]
  have hStd : 0≤(3:ℝ)*W := by positivity
  unfold growingDensityRootNormalizedBasis
  rw [← Matrix.mul_assoc]
  have hRoot := norm_growingDensityRootCofactor_normalized_sq R r a d (3*W) hStd μ
    (fun b ↦ (hμ b).le)
  unfold kernelAnchoredRowCofactor at hRoot
  rw [hRoot,openKernelStandardize,norm_openCofactor_mul_standardize_sq _ a (r,d) (3*W) hStd,
    norm_openCofactor_mul_amplitudeBasis_sq _ a μ (fun b ↦ (hμ b).le)]
  change ((3*W:ℝ)^Fintype.card (DeletedSite i)*P)*‖R.adjugate i k‖^2=
    (‖R.adjugate j k‖^2*Q)*(3*W:ℝ)^Fintype.card (DeletedSite j)
  rw [hCard,mul_assoc,hEqual]
  ring

/-- The grouped arbitrary-deletion formula applies to the normalized
cofactors in the outward-rooted basis. -/
theorem lintegral_growingDensityRootNormalizedCofactor_eq_grouped (hW : 0<W)
    (r : Fin (n+1)) (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b) :
    let y := pathLogMassIncrements μ
    let R (A : BandMatrix W (n+1)) := openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix A z)
    (∫⁻ A,ENNReal.ofReal (‖kernelAnchoredRowCofactor (R A*growingDensityRootNormalizedBasis r a μ)
        (r,a) d‖^2) ∂openMatrixLaw W (n+1)) =
      ENNReal.ofReal (kernelPathBondMassProduct μ*
        ∑ rows : Finset (KernelRetainedSites a n),
          if h : rows.card=(openCofactorAmplitudeColumns a n).card then
            ∑ κ,openCofactorOrientationCoefficient a (r,d) z rows h κ*
              openCofactorBareReferenceTerm a (r,d) z rows κ y
          else 0) := by
  classical
  intro y R
  have hAE := ae_openKernelFullResidual_mulVec_eq_zero z (alignedVector a μ)
    (fun b ↦ by rw [blockMass_alignedVector a μ b (hμ b).le]; exact hμ b)
  calc
    _ = ∫⁻ A,ENNReal.ofReal
        (‖(R A*openPathAmplitudeBasis a μ*openKernelStandardize a).adjugate (Fin.last n,a) (r,d)‖^2)
          ∂openMatrixLaw W (n+1) := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with A hA
      unfold kernelAnchoredRowCofactor
      rw [norm_growingDensityRootNormalizedCofactor_sq_eq_terminal (R A) r a d μ hμ hA]
    _ = _ := by
      rw [lintegral_openArbitraryNormalizedCofactor_eq_determinantMoment a (r,d) z μ hμ,
        determinantMoment_openArbitraryRetained_eq_reference hW a (r,d) z μ hμ]

end NHBandPoisson
