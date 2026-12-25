module

public import NHBandPoisson.OpenCofactorReferenceMinor

/-! Assign the amplitude columns to selected rows and express their
mixed moment as a positive sum of products of local reference minors. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def openCofactorBlockCount (block : I → Fin (n+1)) (b : Fin (n+1)) : ℕ :=
  (Finset.univ.filter fun i ↦ block i=b).card

noncomputable def openCofactorAllocationBeta (W : ℕ) (block : I → Fin (n+1))
    (distinguished : Fin (n+1) → Option I) (b : Fin (n+1)) : ℝ :=
  if (distinguished b).isSome then (3*W:ℝ)/(openCofactorBlockCount block b:ℝ) else 0

theorem openCofactorAllocationBeta_nonneg (W : ℕ) (block : I → Fin (n+1))
    (distinguished : Fin (n+1) → Option I) (b : Fin (n+1)) :
    0≤openCofactorAllocationBeta W block distinguished b := by
  unfold openCofactorAllocationBeta
  split <;> positivity

def openCofactorAllocationMultiplicity (block : I → Fin (n+1)) (κ : OpenPathEdgeAssignment n) : ℝ := by
  classical
  exact if ∀ b, Fintype.card {i : I // block i=b}=Fintype.card (KernelAssignedBonds κ b) then
    ∏ b, ((Fintype.card (KernelAssignedBonds κ b)).factorial:ℝ) else 0

theorem openCofactorAllocationMultiplicity_nonneg (block : I → Fin (n+1)) (κ : OpenPathEdgeAssignment n) :
    0≤openCofactorAllocationMultiplicity block κ := by
  unfold openCofactorAllocationMultiplicity
  split
  · exact Finset.prod_nonneg fun b _ ↦ by positivity
  · exact le_rfl

set_option maxHeartbeats 1200000 in
theorem determinantMoment_openCofactorAmplitudeAllocation (a : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) (block : I → Fin (n+1)) (edge : I ≃ Fin n)
    (distinguished : Fin (n+1) → Option I)
    (hD : ∀ b i, distinguished b=some i → block i=b) :
    let β := openCofactorAllocationBeta W block distinguished
    let y := pathLogMassIncrements μ
    let H (i : I) := (openCofactorBondMoment a μ (block i)
      (if distinguished (block i)=some i then openCofactorRowTilt a z μ (block i) else 0)).submatrix edge edge
    (determinantMoment H).re=kernelPathBondMassProduct μ *
      ∑ κ : OpenPathEdgeAssignment n, openCofactorAllocationMultiplicity block κ *
        ∏ b, maskedReferenceLocalMinor (openPathSlots b)
          (openPathIncidentLog Fin.succ y b) (openPathIncidentLog Fin.castSucc y b)
          (β b) (‖z‖^2) (kernelOrientationSlots κ b) := by
  classical
  intro β y H
  let S (b : Fin (n+1)) := openKernelNeighborMass (alignedVector a μ) b
  let Q (b : Fin (n+1)) := openCofactorRowTilt a z μ b
  let P (b : Fin (n+1)) := openCofactorBondMean a μ b
  let C (i : I) := (openCofactorBondMoment a μ (block i) 0).submatrix edge edge
  let v (b : Fin (n+1)) (i : I) : ℂ := ((S b*Q b:ℝ):ℂ)*P b (edge i)
  let w (b : Fin (n+1)) (i : I) : ℂ := conj (P b (edge i))
  let τ (b : Fin (n+1)) := β b*‖z‖^2*μ b/S b
  let J (b : Fin (n+1)) := openCofactorBondMoment a μ b (τ b)
  have hStart : H=(fun i ↦ C i +
      if distinguished (block i)=some i then Matrix.vecMulVec (v (block i)) (w (block i)) else 0) := by
    funext i
    ext j k
    by_cases hi : distinguished (block i)=some i
    · change openCofactorBondMoment a μ (block i) (if _ then Q (block i) else 0) (edge j) (edge k)=_
      rw [ite_eq_left hi,openCofactorBondMoment_eq_centered_add]
      simp only [C,Matrix.add_apply,Matrix.submatrix_apply,ite_eq_left hi,Matrix.smul_apply,Matrix.vecMulVec_apply,
        Pi.star_apply,Complex.star_def,smul_eq_mul,v,w,P,S,mul_assoc]
    · change openCofactorBondMoment a μ (block i) (if _ then Q (block i) else 0) (edge j) (edge k)=_
      rw [ite_eq_right hi]
      simp [C,hi]
  have hC (i j : I) (h : block i=block j) : C i=C j := by simp [C,h]
  have hEnd : (fun i ↦ C i +
      if (distinguished (block i)).isSome then
        (((Finset.univ.filter (fun j ↦ block j=block i)).card:ℂ)⁻¹) •
          Matrix.vecMulVec (v (block i)) (w (block i)) else 0)=(fun i ↦ (J (block i)).submatrix edge edge) := by
    funext i
    ext j k
    let b := block i
    by_cases hi : (distinguished b).isSome
    · have he : τ b=(openCofactorBlockCount block b:ℝ)⁻¹*Q b := by
        simp only [τ,β,Q,S,openCofactorAllocationBeta,openCofactorRowTilt,ite_eq_left hi]
        ring
      change _ = openCofactorBondMoment a μ b (τ b) (edge j) (edge k)
      rw [openCofactorBondMoment_eq_centered_add,he]
      simp only [C,J,b,Matrix.add_apply,Matrix.submatrix_apply,ite_eq_left hi,Matrix.smul_apply,
        Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,smul_eq_mul,v,w,P,S,
        openCofactorBlockCount,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
      ring
    · have he : τ b=0 := by simp [τ,β,openCofactorAllocationBeta,hi]
      change _ = openCofactorBondMoment a μ b (τ b) (edge j) (edge k)
      rw [he]
      simp [C,b,hi]
  have hJ (b : Fin (n+1)) : (J b).PosSemidef := by
    apply openCofactorBondMoment_posSemidef a μ hμ b
    have hβ := openCofactorAllocationBeta_nonneg W block distinguished b
    have hS := openKernelNeighborMass_aligned_pos a μ hμ b
    exact div_nonneg (mul_nonneg (mul_nonneg hβ (sq_nonneg _)) (hμ b).le) hS.le
  change (determinantMoment H).re=_
  rw [hStart,determinantMoment_spread_optionalBlockMeans C block distinguished hD hC v w,hEnd,
    determinantMoment_repeatedPath_eq_sum block edge J hJ
      (fun b e f h ↦ openCofactorBondMoment_off_incidence a μ b (τ b) e f h)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  unfold repeatedPathOrientationWeight openCofactorAllocationMultiplicity
  split
  · have hLocal (b : Fin (n+1)) :
        (pathAssignedMinor J κ b).det.re =
          (∏ i : KernelAssignedBonds κ b, Real.sqrt (μ i.val.castSucc*μ i.val.succ)) *
            maskedReferenceLocalMinor (openPathSlots b)
              (openPathIncidentLog Fin.succ y b) (openPathIncidentLog Fin.castSucc y b)
              (β b) (‖z‖^2) (kernelOrientationSlots κ b) :=
      detre_openCofactorAssignedMinor a μ hμ κ b (‖z‖^2) β
    simp_rw [hLocal, Finset.prod_mul_distrib]
    have hP : (∏ b, ∏ i : KernelAssignedBonds κ b, Real.sqrt (μ i.val.castSucc*μ i.val.succ)) =
        kernelPathBondMassProduct μ := by
      rw [← Fintype.prod_sigma (fun p : Σ b : Fin (n+1), KernelAssignedBonds κ b ↦
        Real.sqrt (μ p.2.val.castSucc*μ p.2.val.succ))]
      exact Equiv.prod_comp (Equiv.sigmaFiberEquiv κ.val)
        (fun e ↦ Real.sqrt (μ e.castSucc*μ e.succ))
    rw [hP]
    ring
  · simp

end NHBandPoisson
