module

public import NHBandPoisson.PathSlotShares
public import NHBandPoisson.OpenKernelAmplitudeFactors

/-! Identify the dimensionless local minor in (D.2) and extract one
symmetric square-root mass per marked path bond. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

def kernelOrientationSlots (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) : Finset (Fin 3) :=
  (Finset.univ.filter (fun e : Fin n ↦ κ.val e=b)).image (pathBondOutwardSlot b)

theorem center_notMem_kernelOrientationSlots (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) :
    1 ∉ kernelOrientationSlots κ b := by
  intro h
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp h
  exact pathBondOutwardSlot_ne_center b e he

noncomputable def kernelOrientationSlotEquiv (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) :
    KernelAssignedBonds κ b ≃ ↥(kernelOrientationSlots κ b) := by
  let e : KernelAssignedBonds κ b → ↥(kernelOrientationSlots κ b) := fun i ↦
    ⟨pathBondOutwardSlot b i.val,Finset.mem_image.mpr ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩,rfl⟩⟩
  have h (i : KernelAssignedBonds κ b) : PathIncident b i.val :=
    Eq.mp (congrArg (fun v ↦ PathIncident v i.val) i.property) (κ.property i.val)
  apply Equiv.ofBijective e
  constructor
  · intro i j hij
    exact Subtype.ext (pathBondOutwardSlot_injective_of_incident b i.val j.val (h i) (h j) (congrArg Subtype.val hij))
  · intro j
    obtain ⟨i,hi,hj⟩ := Finset.mem_image.mp j.property
    exact ⟨⟨i,(Finset.mem_filter.mp hi).2⟩,Subtype.ext hj⟩

@[simp] theorem kernelOrientationSlotEquiv_apply_val (κ : OpenPathEdgeAssignment n) (b : Fin (n+1))
    (i : KernelAssignedBonds κ b) : (kernelOrientationSlotEquiv κ b i).val = pathBondOutwardSlot b i.val := rfl

noncomputable def kernelReferenceBeta (a d : Fin W) (A : Fin (n+1) → ℕ) (b : Fin (n+1)) : ℝ :=
  if (b,a)=(Fin.last n,d) then 0 else (3 * W) / A b

theorem kernelReferenceBeta_nonneg (a d : Fin W) (A : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    0 ≤ kernelReferenceBeta a d A b := by
  unfold kernelReferenceBeta
  split <;> positivity

theorem kernelLocalAmplitudeTilt_eq_referenceBeta (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) :
    kernelLocalAmplitudeTilt d z μ s b = kernelReferenceBeta a d (kernelSurvivingRowCount s) b * ‖z‖^2 *
      openPathMaskedShare (pathLogMassIncrements μ) b 1 := by
  rw [openPathMaskedShare_center_eq a μ hμ b]
  unfold kernelLocalAmplitudeTilt kernelReferenceBeta
  split_ifs <;> simp [div_eq_mul_inv]
  ring


/-- The determinant on the assigned outward columns is the extracted
symmetric bond-mass product times exactly the masked C.4 minor. -/
theorem kernelOrientationLocalFactor_eq_reference (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) :
    let y := pathLogMassIncrements μ
    kernelOrientationLocalFactor d z μ s κ b =
      (∏ i : KernelAssignedBonds κ b, Real.sqrt (μ i.val.castSucc * μ i.val.succ)) *
        maskedReferenceLocalMinor (openPathSlots b) (openPathIncidentLog Fin.succ y b)
          (openPathIncidentLog Fin.castSucc y b) (kernelReferenceBeta a d (kernelSurvivingRowCount s) b)
          (‖z‖^2) (kernelOrientationSlots κ b) := by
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
  let β := kernelReferenceBeta a d (kernelSurvivingRowCount s) b
  let q := ‖z‖^2
  change (∏ i : F, x i) * (1 + (kernelLocalAmplitudeTilt d z μ s b-1) * ∑ i : F, x i/S) =
    (∏ i : F, B i) * maskedReferenceLocalMinor (openPathSlots b) _ _ β q E
  rw [hprod,hsum,kernelLocalAmplitudeTilt_eq_referenceBeta d z μ hμ s b]
  change _ = (∏ i : F, B i) * ((∏ j ∈ E, R j) *
    ((∑ j ∈ Eᶜ, P j) + β*q*P 1*(∑ j ∈ E, P j)))
  rw [hcompl]
  change (∏ i : F, B i) * (∏ j ∈ E, R j) * (1 + (β*q*P 1 - 1)*∑ j ∈ E, P j) = _
  ring

noncomputable def kernelPathBondMassProduct (μ : Fin (n+1) → ℝ) : ℝ :=
  ∏ i : Fin n, Real.sqrt (μ i.castSucc * μ i.succ)

/-- Grouping by assigned vertex extracts every symmetric bond factor
exactly once, for every orientation. -/
theorem prod_kernelOrientationLocalFactor_eq_reference (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n)) (κ : OpenPathEdgeAssignment n) :
    let y := pathLogMassIncrements μ
    (∏ b, kernelOrientationLocalFactor d z μ s κ b) =
      kernelPathBondMassProduct μ * ∏ b, maskedReferenceLocalMinor (openPathSlots b)
        (openPathIncidentLog Fin.succ y b) (openPathIncidentLog Fin.castSucc y b)
        (kernelReferenceBeta a d (kernelSurvivingRowCount s) b) (‖z‖^2) (kernelOrientationSlots κ b) := by
  let B (i : Fin n) := Real.sqrt (μ i.castSucc * μ i.succ)
  have hP : (∏ b, ∏ i : KernelAssignedBonds κ b, B i.val) = kernelPathBondMassProduct μ := by
    rw [← Fintype.prod_sigma (fun z : Σ b : Fin (n+1), KernelAssignedBonds κ b ↦ B z.2.val)]
    exact Equiv.prod_comp (Equiv.sigmaFiberEquiv κ.val) B
  simp_rw [kernelOrientationLocalFactor_eq_reference d z μ hμ s κ]
  rw [Finset.prod_mul_distrib, hP]

end NHBandPoisson
