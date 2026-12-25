module

public import NHBandPoisson.OpenCofactorBondMoment

/-! The normalized determinant on any assigned group of bonds extracts
their symmetric square-root masses and the local reference minor. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem detre_openCofactorAssignedMinor (a : Fin W) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0<μ b) (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) (q : ℝ) (β : Fin (n+1) → ℝ) :
    let y := pathLogMassIncrements μ
    let S := openKernelNeighborMass (alignedVector a μ) b
    ((pathAssignedMinor (fun j ↦ openCofactorBondMoment a μ j (β j*q*μ j /
        openKernelNeighborMass (alignedVector a μ) j)) κ b).det).re =
      (∏ i : KernelAssignedBonds κ b, Real.sqrt (μ i.val.castSucc * μ i.val.succ)) *
        maskedReferenceLocalMinor (openPathSlots b) (openPathIncidentLog Fin.succ y b)
          (openPathIncidentLog Fin.castSucc y b) (β b) q (kernelOrientationSlots κ b) := by
  let y := pathLogMassIncrements μ
  let S := openKernelNeighborMass (alignedVector a μ) b
  let F := KernelAssignedBonds κ b
  let E := kernelOrientationSlots κ b
  let e := kernelOrientationSlotEquiv κ b
  let R := shareRootRatio (openPathIncidentLog Fin.succ y b) (openPathIncidentLog Fin.castSucc y b)
  let P := openPathMaskedShare y b
  let B (i : F) := Real.sqrt (μ i.val.castSucc * μ i.val.succ)
  let x (i : F) := μ (pathBondOutwardVertex b i.val)
  have h (i : F) : PathIncident b i.val :=
    Eq.mp (congrArg (fun v ↦ PathIncident v i.val) i.property) (κ.property i.val)
  have hroot (i : F) : x i = B i * R (e i).val :=
    pathBondOutward_mass_eq_rootRatio μ hμ b i.val (h i)
  have hshare (i : F) : x i/S = P (e i).val :=
    (openPathMaskedShare_outward_eq a μ hμ b i.val (h i)).symm
  have hprod : (∏ i : F, x i) = (∏ i : F, B i) * ∏ j ∈ E, R j := by
    simp_rw [hroot]
    rw [Finset.prod_mul_distrib,← Finset.prod_coe_sort E R]
    exact congrArg ((∏ i : F, B i) * ·) (Equiv.prod_comp e (fun j ↦ R j.val))
  have hsum : (∑ i : F, x i/S) = ∑ j ∈ E, P j := by
    simp_rw [hshare]
    rw [← Finset.sum_coe_sort E P]
    exact Equiv.sum_comp e (fun j ↦ P j.val)
  have hcompl : (∑ j ∈ Eᶜ, P j) = 1 - ∑ j ∈ E, P j := by
    have he := Finset.sum_add_sum_compl E P
    have hOne : (∑ j, P j)=1 := sum_openPathMaskedShare y b
    linarith only [he,hOne]
  let τ := β b*q*μ b/S
  have hS : 0<S := openKernelNeighborMass_aligned_pos a μ hμ b
  let N : Matrix F F ℂ := (S:ℂ) • bondLocalMoment (fun i ↦ x i/S)
    (fun i ↦ (pathBondLocalSign b i.val:ℂ)) τ
  have hN : pathAssignedMinor (fun j ↦ openCofactorBondMoment a μ j (β j*q*μ j /
        openKernelNeighborMass (alignedVector a μ) j)) κ b=N := by
    have hP : (openCofactorBondShare a μ b ∘ (Subtype.val : F → Fin n))=(fun i ↦ x i/S) := by
      funext i
      exact ite_eq_left (h i)
    change ((S:ℂ) • bondLocalMoment (openCofactorBondShare a μ b)
      (fun i ↦ (pathBondLocalSign b i:ℂ)) τ).submatrix Subtype.val Subtype.val=N
    rw [Matrix.submatrix_smul]
    change (S:ℂ) • ((bondLocalMoment (openCofactorBondShare a μ b)
      (fun i ↦ (pathBondLocalSign b i:ℂ)) τ).submatrix (Subtype.val : F → Fin n) Subtype.val)=N
    rw [bondLocalMoment_submatrix _ Subtype.val_injective,hP]
    rfl
  have hDet : N.det.re=(∏ i : F,x i)*(1+(τ-1)*∑ i : F,x i/S) := by
    unfold N
    rw [Matrix.det_smul,det_bondLocalMoment _ _ (fun i : F ↦ norm_pathBondLocalSign_complex b i.val)]
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    have hp : S^Fintype.card F*(∏ i : F,x i/S)=∏ i,x i := by
      rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,mul_comm,
        div_mul_cancel₀ _ (pow_ne_zero _ hS.ne')]
    rw [← mul_assoc,hp]
  dsimp only
  rw [hN,hDet]
  change (∏ i : F, x i) * (1 + (β b*q*μ b/S-1) * ∑ i : F, x i/S) =
    (∏ i : F, B i) * maskedReferenceLocalMinor (openPathSlots b) _ _ (β b) q E
  rw [hprod,hsum,mul_div_assoc,← openPathMaskedShare_center_eq a μ hμ b]
  change _ = (∏ i : F, B i) * ((∏ j ∈ E, R j) *
    ((∑ j ∈ Eᶜ, P j) + β b*q*P 1*(∑ j ∈ E, P j)))
  rw [hcompl]
  change (∏ i : F, B i) * (∏ j ∈ E, R j) * (1 + (β b*q*P 1 - 1)*∑ j ∈ E, P j) = _
  ring


end NHBandPoisson
