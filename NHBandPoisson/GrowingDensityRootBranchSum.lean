module

public import NHBandPoisson.GrowingDensityRootSpreadMoment

/-! The actual root cofactor yields the forced-profile, sign and
transportation-table expansion of the two pinned branches. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

private theorem determinantMoment_rootTransverse_byMargins (r : Fin (n+1)) (d : Fin W)
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a (r,d))
    (rows : Finset (GrowingDensityRootRemaining s)) (h : rows.card=(growingDensityRootRemainingAmplitude s).card) :
    let cols := growingDensityRootRemainingAmplitude s
    let f := assignmentComplEquiv rows cols h
    let A := growingDensityPinnedTableCapacity W r (kernelForcedLabelCount s)
    let T := kernelTransverseCapacity W (kernelForcedLabelCount s)
    let p := subsetBlockProfile rows (growingDensityRootRemainingBlock (r,d) s)
    determinantMoment (fun i : {j // j∉rows} ↦
      (growingDensityRootUnforcedTransverse a (r,d) i.val.val).submatrix
        (fun j ↦ (f j).val.val) (fun j ↦ (f j).val.val)) =
      (kernelTransverseTableSum (fun b ↦ A b-p b) T:ℂ) := by
  intro cols f A T p
  let R := {i : GrowingDensityRootRemaining s // i∉rows}
  let C := {j : GrowingDensityRootRemaining s // j∉cols}
  let block := growingDensityRootRemainingBlock (r,d) s
  let rb (i : R) := block i.val
  let cb (j : C) := j.val.val.val.1
  have hEq (i : R) :
      (growingDensityRootUnforcedTransverse a (r,d) i.val.val).submatrix
        (fun j ↦ (f j).val.val) (fun j ↦ (f j).val.val)=
      (Matrix.diagonal (fun j : R ↦ if OpenAdjacent (rb i) (cb (f j)) then 1 else 0):Matrix R R ℂ) := by
    ext j k
    have hc (u : R) : (f u).val.val.val.2≠a := fun hb ↦ (f u).property
      ((mem_growingDensityRootRemainingAmplitude s _).mpr hb)
    have he (j k : R) : (f j).val.val=(f k).val.val ↔ j=k :=
      ⟨fun h ↦ f.injective (Subtype.ext (Subtype.ext h)),fun h ↦ h ▸ rfl⟩
    simp [growingDensityRootUnforcedTransverse,Matrix.diagonal_apply,hc,he,rb,cb,block,
      growingDensityRootRemainingBlock,growingDensityRootRowBlock]
  have hr (b : Fin (n+1)) : Fintype.card {i // rb i=b}=A b-p b := by
    have hm : Fintype.card {i : GrowingDensityRootRemaining s // block i=b}=A b :=
      card_growingDensityRootRemainingBlock r b a d s hs
    have hm' : subsetBlockProfile Finset.univ block b=A b := by
      unfold subsetBlockProfile
      rw [← Fintype.card_subtype]
      exact hm
    rw [← hm']
    exact card_fiber_complement_subsetBlockProfile rows block b
  have hc (b : Fin (n+1)) : Fintype.card {j // cb j=b}=T b :=
    card_growingDensityRootRemainingTransverse (r,d) s hs b
  simp_rw [hEq]
  have hRaw := @determinantMoment_supportedTransverse R C (Fin (n+1)) (Fin (n+1))
    _ _ _ _ _ _ _ _ (f : R≃C) rb cb (@OpenAdjacent (n+1)) (fun i j ↦ inferInstanceAs (Decidable (OpenAdjacent i j)))
  have hCan := sum_supportedAllocation_canonical (R:=R) (C:=C) rb cb (fun b ↦ A b-p b) T hr hc
    (@OpenAdjacent (n+1))
  rw [hRaw]
  unfold kernelTransverseTableSum
  convert hCan using 1

private def rootRemainingBondEquiv (d : Site W (n+1)) (s : Finset (KernelRetainedSites a n))
    (hs : s⊆growingDensityRootForcedCoordinates a d) :
    Fin n≃{i : GrowingDensityRootRemaining s // i∈growingDensityRootRemainingAmplitude s} :=
  let E := growingDensityRootRemainingBond d s hs
  Equiv.ofBijective (fun e ↦ ⟨E e,(mem_growingDensityRootRemainingAmplitude_iff_bond d s hs _).mpr ⟨e,rfl⟩⟩)
    ⟨fun _ _ h ↦ E.injective (congrArg Subtype.val h),fun i ↦ by
      obtain ⟨j,hj⟩ := (mem_growingDensityRootRemainingAmplitude_iff_bond d s hs _).mp i.property
      exact ⟨j,Subtype.ext hj⟩⟩

private theorem determinantMoment_rootAmplitude_byOrientation (r : Fin (n+1)) (d : Fin W)
    (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b)
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a (r,d))
    (rows : Finset (GrowingDensityRootRemaining s)) (h : rows.card=(growingDensityRootRemainingAmplitude s).card) :
    let cols := growingDensityRootRemainingAmplitude s
    let f := assignmentEquiv rows cols h
    let A := growingDensityPinnedTableCapacity W r (kernelForcedLabelCount s)
    let p := subsetBlockProfile rows (growingDensityRootRemainingBlock (r,d) s)
    (determinantMoment (fun i : {j // j∈rows} ↦
      (growingDensityRootSpreadAmplitude r a d z μ s hs i.val).submatrix
        (fun j ↦ (f j).val) (fun j ↦ (f j).val))).re =
      kernelPathBondMassProduct μ * ∑ κ : OpenPathEdgeAssignment n,
        if p=kernelOrientationMultiplicity κ then
          (∏ b, ((kernelOrientationMultiplicity κ b).factorial:ℝ)) *
            ∏ b, growingDensityPinnedFixedSignRowFactor W r (decide (a≠d)) A (‖z‖^2)
              (pathLogMassIncrements μ) κ b
        else 0 := by
  intro cols f A p
  let I := {i : GrowingDensityRootRemaining s // i∈rows}
  let E := growingDensityRootRemainingBond (r,d) s hs
  let e := f.trans (rootRemainingBondEquiv (r,d) s hs).symm
  let block (i : I) := growingDensityRootRemainingBlock (r,d) s i.val
  let β (b : Fin (n+1)) := growingDensityPinnedReferenceBeta W r (decide (a≠d)) A b
  let τ (b : Fin (n+1)) := β b*‖z‖^2*μ b/openKernelNeighborMass (alignedVector a μ) b
  let J (b : Fin (n+1)) := openCofactorBondMoment a μ b (τ b)
  have hj (j : I) : (f j).val=E (e j) :=
    (congrArg Subtype.val ((rootRemainingBondEquiv (r,d) s hs).apply_symm_apply (f j))).symm
  have hRow (i : I) :
      (growingDensityRootSpreadAmplitude r a d z μ s hs i.val).submatrix
        (fun j ↦ (f j).val) (fun j ↦ (f j).val)=(J (block i)).submatrix e e := by
    ext j k
    simp only [Matrix.submatrix_apply,hj,growingDensityRootSpreadAmplitude,E,block,τ,β,A,J,
      growingDensityRootLiftBondMatrix_apply]
  have hJ (b : Fin (n+1)) : (J b).PosSemidef := by
    apply openCofactorBondMoment_posSemidef a μ hμ
    have hβ : 0≤β b := by unfold β growingDensityPinnedReferenceBeta; split <;> positivity
    exact div_nonneg (mul_nonneg (mul_nonneg hβ (sq_nonneg _)) (hμ _).le)
      (openKernelNeighborMass_aligned_pos a μ hμ _).le
  simp_rw [hRow]
  rw [determinantMoment_repeatedPath_eq_sum block e J hJ
    (fun b j k h ↦ openCofactorBondMoment_off_incidence a μ b (τ b) j k h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  unfold repeatedPathOrientationWeight
  have hp : (∀ b,Fintype.card {i : I // block i=b}=Fintype.card (KernelAssignedBonds κ b)) ↔
      p=kernelOrientationMultiplicity κ := by
    simp_rw [show ∀ b,Fintype.card {i : I // block i=b}=p b from fun b ↦
      card_fiber_subsetBlockProfile rows (growingDensityRootRemainingBlock (r,d) s) b]
    exact funext_iff.symm
  by_cases hκ : p=kernelOrientationMultiplicity κ
  · rw [ite_eq_left (hp.mpr hκ),ite_eq_left hκ]
    have hLocal (b : Fin (n+1)) : (pathAssignedMinor J κ b).det.re=
        (∏ i : KernelAssignedBonds κ b,Real.sqrt (μ i.val.castSucc*μ i.val.succ))*
          growingDensityPinnedFixedSignRowFactor W r (decide (a≠d)) A (‖z‖^2)
            (pathLogMassIncrements μ) κ b :=
      detre_openCofactorAssignedMinor a μ hμ κ b (‖z‖^2) β
    simp_rw [hLocal,Finset.prod_mul_distrib]
    have hP : (∏ b,∏ i : KernelAssignedBonds κ b,Real.sqrt (μ i.val.castSucc*μ i.val.succ))=
        kernelPathBondMassProduct μ := by
      rw [← Fintype.prod_sigma (fun p : Σ b : Fin (n+1),KernelAssignedBonds κ b ↦
        Real.sqrt (μ p.2.val.castSucc*μ p.2.val.succ))]
      exact Equiv.prod_comp (Equiv.sigmaFiberEquiv κ.val)
        (fun e ↦ Real.sqrt (μ e.castSucc*μ e.succ))
    rw [hP]
    exact mul_left_comm _ _ _
  · have hn : ¬∀ b,Fintype.card {i : I // block i=b}=Fintype.card (KernelAssignedBonds κ b) :=
      fun h ↦ hκ (hp.mp h)
    rw [ite_eq_right hn,ite_eq_right hκ,mul_zero]

set_option maxHeartbeats 1500000 in
theorem determinantMoment_growingDensityRootUnforced_eq_raw (hW : 0<W)
    (r : Fin (n+1)) (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b)
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a (r,d)) :
    let A := growingDensityPinnedTableCapacity W r (kernelForcedLabelCount s)
    let T := kernelTransverseCapacity W (kernelForcedLabelCount s)
    (determinantMoment (fun i : GrowingDensityRootRemaining s ↦
      (growingDensityRootUnforcedMoment a (r,d) z μ i.val).submatrix Subtype.val Subtype.val)).re =
      kernelPathBondMassProduct μ*∑ κ : OpenPathEdgeAssignment n,
        kernelRawOrientationTableCoefficient A T κ*
          ∏ b, growingDensityPinnedFixedSignRowFactor W r (decide (a≠d)) A (‖z‖^2)
            (pathLogMassIncrements μ) κ b := by
  classical
  intro A T
  let cols := growingDensityRootRemainingAmplitude s
  let block := growingDensityRootRemainingBlock (r,d) s
  let B := growingDensityRootSpreadAmplitude r a d z μ s hs
  let C (i : GrowingDensityRootRemaining s) : Matrix (GrowingDensityRootRemaining s)
      (GrowingDensityRootRemaining s) ℂ :=
    (growingDensityRootUnforcedTransverse a (r,d) i.val).submatrix Subtype.val Subtype.val
  let p (rows : Finset (GrowingDensityRootRemaining s)) := subsetBlockProfile rows block
  let R (rows : Finset (GrowingDensityRootRemaining s)) :=
    if h : rows.card=cols.card then assignedMinorProduct B C rows cols h else 0
  let K := kernelPathBondMassProduct μ
  let U (κ : OpenPathEdgeAssignment n) := ∏ b, ((kernelOrientationMultiplicity κ b).factorial:ℝ)
  let V (κ : OpenPathEdgeAssignment n) := ∏ b, growingDensityPinnedFixedSignRowFactor W r
    (decide (a≠d)) A (‖z‖^2) (pathLogMassIncrements μ) κ b
  let D (κ : OpenPathEdgeAssignment n) := kernelTransverseTableSum (fun b ↦ A b-kernelOrientationMultiplicity κ b) T
  have hB (i j k : GrowingDensityRootRemaining s) (h : j∉cols ∨ k∉cols) : B i j k=0 := by
    have H (j : GrowingDensityRootRemaining s) (hj : j∉cols) :
        ¬∃ e,growingDensityRootRemainingBond (r,d) s hs e=j :=
      fun he ↦ hj ((mem_growingDensityRootRemainingAmplitude_iff_bond _ _ _ _).mpr he)
    unfold B growingDensityRootSpreadAmplitude
    exact growingDensityRootLiftBondMatrix_zero _ _ _ _ (h.imp (H j) (H k))
  have hC (i j k : GrowingDensityRootRemaining s) (h : j∈cols ∨ k∈cols) : C i j k=0 := by
    by_cases hjk : j=k
    · subst k
      have hj := (mem_growingDensityRootRemainingAmplitude s j).mp (h.elim id id)
      simp [C,growingDensityRootUnforcedTransverse,hj]
    · have hne : j.val≠k.val := fun h ↦ hjk (Subtype.ext h)
      simp [C,growingDensityRootUnforcedTransverse,hne]
  have hBp (i : GrowingDensityRootRemaining s) : (B i).PosSemidef :=
    growingDensityRootSpreadAmplitude_posSemidef r a d z μ hμ s hs i
  have hCp (i : GrowingDensityRootRemaining s) : (C i).PosSemidef := by
    apply Matrix.PosSemidef.submatrix
    apply Matrix.PosSemidef.diagonal
    intro j
    change 0≤(if j.val.2≠a ∧ OpenAdjacent (block i) j.val.1 then (1:ℂ) else 0)
    split <;> simp
  rw [determinantMoment_growingDensityRootUnforced_spread hW r a d z μ hμ s hs,
    determinantMoment_split_columns B C cols hB hC hBp hCp,Complex.re_sum]
  change (∑ rows,(R rows).re)=_
  have hOne (rows : Finset (GrowingDensityRootRemaining s)) :
      (R rows).re=K*∑ κ : OpenPathEdgeAssignment n,
        if p rows=kernelOrientationMultiplicity κ then U κ*V κ*D κ else 0 := by
    by_cases h : rows.card=cols.card
    · unfold R
      rw [dite_eq_left h]
      let f := assignmentEquiv rows cols h
      let g := assignmentComplEquiv rows cols h
      change ((determinantMoment (fun i : {j // j∈rows} ↦ (B i.val).submatrix
          (fun j ↦ (f j).val) (fun j ↦ (f j).val)))*
        (determinantMoment (fun i : {j // j∉rows} ↦
          (growingDensityRootUnforcedTransverse a (r,d) i.val.val).submatrix
            (fun j ↦ (g j).val.val) (fun j ↦ (g j).val.val)))).re=_
      rw [determinantMoment_rootTransverse_byMargins r d s hs rows h,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
        determinantMoment_rootAmplitude_byOrientation r d z μ hμ s hs rows h,mul_assoc,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro κ _
      by_cases hκ : p rows=kernelOrientationMultiplicity κ
      · have he : subsetBlockProfile rows (growingDensityRootRemainingBlock (r,d) s)=
          kernelOrientationMultiplicity κ := hκ
        rw [ite_eq_left he,ite_eq_left hκ,he]
      · have he : subsetBlockProfile rows (growingDensityRootRemainingBlock (r,d) s)≠
          kernelOrientationMultiplicity κ := hκ
        rw [ite_eq_right he,ite_eq_right hκ,zero_mul]
    · unfold R
      rw [dite_eq_right h,Complex.zero_re]
      symm
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro κ _
      apply ite_eq_right
      intro hp
      apply h
      change rows.card=(growingDensityRootRemainingAmplitude s).card
      rw [growingDensityRootRemainingAmplitude_eq_map (r,d) s hs,Finset.card_map,
        Finset.card_univ,Fintype.card_fin,← sum_subsetBlockProfile rows block]
      change ∑ b,p rows b=n
      rw [hp,sum_kernelOrientationMultiplicity]
  simp_rw [hOne]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro κ _
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter (fun rows : Finset (GrowingDensityRootRemaining s) ↦
      p rows=kernelOrientationMultiplicity κ)) =
        blockFilteredSubsets Finset.univ block (kernelOrientationMultiplicity κ) := by
    ext rows
    simp only [blockFilteredSubsets,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powerset,
      Finset.subset_univ,funext_iff,p,subsetBlockProfile]
  rw [hfilter,Finset.sum_const,nsmul_eq_mul,card_blockFilteredSubsets]
  have hA (b : Fin (n+1)) : (Finset.univ.filter (fun i ↦ block i=b)).card=A b := by
    rw [← Fintype.card_subtype]
    exact card_growingDensityRootRemainingBlock r b a d s hs
  simp_rw [hA]
  unfold kernelRawOrientationTableCoefficient U V D
  ring

set_option maxHeartbeats 1300000 in
theorem determinantMoment_openArbitraryRetained_eq_rootRawBranch (hW : 0<W)
    (r : Fin (n+1)) (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b) :
    (determinantMoment (openArbitraryRetainedMoments a (r,d) z μ)).re =
      kernelPathBondMassProduct μ*
        growingDensityPinnedRawBranchSum W r (decide (a≠d)) (‖z‖^2) (pathLogMassIncrements μ) := by
  let U := growingDensityRootForcedCoordinates a (r,d)
  let K := kernelPathBondMassProduct μ
  let q : ℝ := ‖z‖^2
  let y := pathLogMassIncrements μ
  let F := growingDensityPinnedRawForcedProfileWeight W r (decide (a≠d)) q y
  let block (i : KernelRetainedSites a n) := i.val.1
  let cap := growingDensityPinnedForcedCapacity W r (decide (a≠d))
  let P := subsetBlockProfiles U block
  have hCap (b : Fin (n+1)) : subsetBlockProfile U block b=cap b :=
    card_growingDensityRootForcedBlock r b a d
  have hP (l : Fin (n+1)→ℕ) : l∈P ↔ ∀ b,l b≤cap b := by
    change l∈subsetBlockProfiles U block ↔ _
    rw [mem_subsetBlockProfiles_iff]
    simp_rw [hCap]
  have hAll : P⊆kernelAllForcedProfiles W n := by
    intro l hl
    apply (mem_kernelAllForcedProfiles hW _).mpr
    intro b
    apply ((hP l).mp hl b).trans
    change growingDensityPinnedForcedCapacity W r (decide (a≠d)) b≤W-1
    unfold growingDensityPinnedForcedCapacity
    split <;> omega
  have hWeight : kernelForcedDiagonalWeight W z=((3*(W:ℝ)*q:ℝ):ℂ) := by
    simp [kernelForcedDiagonalWeight,q,Complex.ofReal_mul]
  rw [determinantMoment_openArbitraryRetained_forced hW a (r,d) z μ hμ,Complex.re_sum]
  calc
    _ = ∑ s ∈ U.powerset,K*F (subsetBlockProfile s block) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' : s⊆U := Finset.mem_powerset.mp hs
      rw [hWeight,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        determinantMoment_growingDensityRootUnforced_eq_raw hW r a d z μ hμ s hs']
      have hN : s.card=∑ b,kernelForcedLabelCount s b := (sum_subsetBlockProfile s block).symm
      rw [hN]
      unfold F growingDensityPinnedRawForcedProfileWeight
      exact mul_left_comm _ _ _
    _ = K*∑ s ∈ U.powerset,F (subsetBlockProfile s block) := by rw [Finset.mul_sum]
    _ = _ := by
      rw [sum_powerset_groupByBlockProfile]
      change K*(∑ l ∈ P,(∏ b,(subsetBlockProfile U block b).choose (l b):ℕ)*F l)=_
      simp_rw [hCap]
      unfold growingDensityPinnedRawBranchSum
      congr 1
      push_cast
      change (∑ l ∈ P,(∏ b,((cap b).choose (l b):ℝ))*F l)=
        ∑ l ∈ kernelAllForcedProfiles W n,(∏ b,((cap b).choose (l b):ℝ))*F l
      apply Finset.sum_subset hAll
      intro l _ hl
      have hMissing : ¬∀ b,l b≤cap b := fun h ↦ hl ((hP l).mpr h)
      push Not at hMissing
      obtain ⟨b,hb⟩ := hMissing
      have hZero : (∏ b₂,((cap b₂).choose (l b₂):ℝ))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) (by simp [Nat.choose_eq_zero_of_lt hb])
      rw [hZero,zero_mul]

theorem lintegral_growingDensityRootNormalizedCofactor_eq_rawBranch (hW : 0<W)
    (r : Fin (n+1)) (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b) :
    let R (A : BandMatrix W (n+1)) := openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix A z)
    (∫⁻ A,ENNReal.ofReal (‖kernelAnchoredRowCofactor (R A*growingDensityRootNormalizedBasis r a μ)
        (r,a) d‖^2) ∂openMatrixLaw W (n+1)) =
      ENNReal.ofReal (kernelPathBondMassProduct μ*
        growingDensityPinnedRawBranchSum W r (decide (a≠d)) (‖z‖^2) (pathLogMassIncrements μ)) := by
  intro R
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
        determinantMoment_openArbitraryRetained_eq_rootRawBranch hW r a d z μ hμ]

private theorem determinantMoment_rootNormalizedRetained_nonneg (r : Fin (n+1))
    (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) :
    0≤(determinantMoment (growingDensityRootNormalizedRetainedMoments r a d z μ)).re := by
  let ν (s : Site W (n+1)) := openKernelGaussianRows s
  let row := growingDensityRootNormalizedAffineRow r a d z μ
  let : ∀ s, SigmaFinite (ν s) := fun _ ↦ by unfold ν openKernelGaussianRows; infer_instance
  have hI (s c e : Site W (n+1)) :
      Integrable (fun y ↦ row s y c*conj (row s y e)) (ν s) := by
    simp only [row,growingDensityRootNormalizedAffineRow_eq,ν,openKernelGaussianRows]
    exact integrable_gaussianRowAffine_mul_conj (6*(W:ℝ≥0))⁻¹ _ _ _ _
  have hMoment := integral_norm_det_sq_eq_determinantMoment ν row hI
  rw [integral_complex_ofReal] at hMoment
  have hm (s : Site W (n+1)) : Matrix.of (fun c e ↦ ∫ y,row s y c*conj (row s y e) ∂ν s)=
      growingDensityRootNormalizedRowSecondMoment r a d z μ s := by
    ext c e
    exact integral_growingDensityRootNormalizedAffineRow r a d z μ s c e
  simp_rw [hm] at hMoment
  rw [← determinantMoment_growingDensityRootNormalizedRetained,← hMoment,Complex.ofReal_re]
  exact integral_nonneg (fun _ ↦ sq_nonneg _)

/-- The retained normalized mixed determinant at the physical root is
exactly the pinned raw branch sum with its symmetric bond mass factor. -/
theorem determinantMoment_growingDensityRootNormalizedRetained_eq_rawBranch (hW : 0<W)
    (r : Fin (n+1)) (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b) :
    (determinantMoment (growingDensityRootNormalizedRetainedMoments r a d z μ)).re=
      kernelPathBondMassProduct μ*
        growingDensityPinnedRawBranchSum W r (decide (a≠d)) (‖z‖^2) (pathLogMassIncrements μ) := by
  have h₁ := determinantMoment_rootNormalizedRetained_nonneg r a d z μ
  have h₂ : 0≤kernelPathBondMassProduct μ*
      growingDensityPinnedRawBranchSum W r (decide (a≠d)) (‖z‖^2) (pathLogMassIncrements μ) := by
    rw [← determinantMoment_openArbitraryRetained_eq_rootRawBranch hW r a d z μ hμ]
    apply determinantMoment_nonneg
    intro i
    rw [openArbitraryRetainedMoments_eq_split hW a (r,d) z μ hμ i]
    exact (openCofactorAmplitudeMoment_posSemidef hW a (r,d) z μ hμ i).add
      (openCofactorTransverseMoment_posSemidef a (r,d) z i)
  have h :=
    (lintegral_growingDensityRootNormalizedCofactor_eq_determinantMoment r a d z μ).symm.trans
      (lintegral_growingDensityRootNormalizedCofactor_eq_rawBranch hW r a d z μ hμ)
  simpa only [ENNReal.toReal_ofReal h₁,ENNReal.toReal_ofReal h₂] using congrArg ENNReal.toReal h

end NHBandPoisson
