module

public import NHBandPoisson.GrowingDensityPinnedFrozenTransfer
public import NHBandPoisson.GrowingDensityPinnedFrozenMessages
public import NHBandPoisson.GrowingDensityPinnedBranchRatioComparison
public import NHBandPoisson.KernelTableTransfer

/-! Conditional on a table, every actual transverse orientation has
the weight of a finite sign path times the table's common factor. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {m : ℕ}

def growingDensityPinnedTransverseStart (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (s : Fin 2) : ℝ :=
  let e : Fin (m+1) := 0
  let A := growingDensityPinnedTableCapacity W r x.1
  ((x.2 (if s=0 then e.castSucc else e.succ) (growingDensityPinnedColumnOwner r e):ℝ)/W) *
    maskedReferenceLocalMinor (openPathSlots (0 : Fin (m+2))) 0 (y 0)
      (growingDensityPinnedReferenceBeta W r true A 0) q (kernelOutgoingSlots s)

def growingDensityPinnedTransverseEnd (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (s : Fin 2) : ℝ :=
  let A := growingDensityPinnedTableCapacity W r x.1
  maskedReferenceLocalMinor (openPathSlots (Fin.last (m+1))) (y (Fin.last m)) 0
    (growingDensityPinnedReferenceBeta W r true A (Fin.last (m+1))) q (kernelIncomingSlots s)

def growingDensityPinnedTransverseSignWeight (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (s : Fin (m+1) → Fin 2) : ℝ :=
  growingDensityTransferSignWeight (growingDensityPinnedTransverseStart W r q y x)
    (growingDensityPinnedTransverseEnd W r q y x) (growingDensityPinnedTransverseInteriorTransfer W r q y x) s

def growingDensityPinnedTransverseCommonFactor (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (x : KernelFullTable (m+1)) : ℝ :=
  growingDensityPinnedTableReferenceWeight W r q x *
    growingDensityPinnedReferenceBranchFactor W r true (growingDensityPinnedTableCapacity W r x.1)

theorem growingDensityPinnedTransverseTableWeight_eq_signWeight (W : ℕ) (r : Fin (m+2))
    (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (s : Fin (m+1) → Fin 2) :
    growingDensityPinnedFixedSignTableWeight W r true (kernelPathSignEquiv (m+1) s) q y x =
      growingDensityPinnedTransverseCommonFactor W r q x *
      growingDensityPinnedTransverseSignWeight W r q y x s := by
  let κ := kernelPathSignEquiv (m+1) s
  let A := growingDensityPinnedTableCapacity W r x.1
  let M := growingDensityPinnedFixedSignMarkFactor W r κ x
  let L := growingDensityPinnedFixedSignRowFactor W r true A q y κ
  let H := growingDensityPinnedTransverseCommonFactor W r q x
  have hStart : growingDensityPinnedTransverseStart W r q y x (s 0)=M 0*L 0 := by
    unfold growingDensityPinnedTransverseStart M L growingDensityPinnedFixedSignMarkFactor
      growingDensityPinnedFixedSignRowFactor
    rw [kernelPathStart_slots,openPathIncidentLog_start,
      show (0:Fin (m+2))=(0:Fin (m+1)).castSucc from rfl,openPathIncidentLog_castSucc,
      kernelPathSignEquiv_apply_val]
  have hEnd : growingDensityPinnedTransverseEnd W r q y x (s (Fin.last m))=L (Fin.last (m+1)) := by
    unfold growingDensityPinnedTransverseEnd L growingDensityPinnedFixedSignRowFactor
    rw [kernelPathEnd_slots,openPathIncidentLog_end,← Fin.succ_last,openPathIncidentLog_succ]
  have hT : (∏ j : Fin m,growingDensityPinnedTransverseInteriorTransfer W r q y x j
      (s j.castSucc) (s j.succ)) = ∏ j : Fin m,M j.succ*L j.succ.castSucc :=
    Finset.prod_congr rfl fun j _ ↦ growingDensityPinnedTransverseInteriorTransfer_eq_local W r q y x s j
  have hWeight : growingDensityPinnedTransverseSignWeight W r q y x s=(∏ e,M e)*(∏ i,L i) := by
    unfold growingDensityPinnedTransverseSignWeight growingDensityTransferSignWeight
    rw [hStart,hEnd,hT,Finset.prod_mul_distrib]
    rw [Fin.prod_univ_succ M,Fin.prod_univ_castSucc L,
      Fin.prod_univ_succ (fun b ↦ L b.castSucc),Fin.castSucc_zero]
    ring
  rw [hWeight]
  unfold growingDensityPinnedFixedSignTableWeight growingDensityPinnedFixedSignTableFactor
    growingDensityPinnedTransverseCommonFactor
  change growingDensityPinnedTableReferenceWeight W r q x *
      (growingDensityPinnedReferenceBranchFactor W r true A*(∏ e,M e)*(∏ i,L i))=
    growingDensityPinnedTableReferenceWeight W r q x * growingDensityPinnedReferenceBranchFactor W r true A *
      ((∏ e,M e)*(∏ i,L i))
  ring

theorem growingDensityPinnedFixedTableBranchMass_transverse_eq_signSum
    (W : ℕ) (r : Fin (m+2)) (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) :
    growingDensityPinnedFixedTableBranchMass W r true q y x =
      growingDensityPinnedTransverseCommonFactor W r q x *
        ∑ s,growingDensityPinnedTransverseSignWeight W r q y x s := by
  unfold growingDensityPinnedFixedTableBranchMass
  rw [← Fintype.sum_equiv (kernelPathSignEquiv (m+1)) _ _ (fun _ ↦ rfl),Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ growingDensityPinnedTransverseTableWeight_eq_signWeight W r q y x s

theorem growingDensityPinnedFixedTableBranchMass_distinguished_eq_signSum
    {W : ℕ} (hW : 2≤W) (r : Fin (m+2)) (q : ℝ) (hq : 0≤q) (hq' : q≤1)
    (D : ℝ) (hD : 0≤D) (y : Fin (m+1) → ℝ) (hy : ∀ e,|y e|≤D)
    (x : KernelFullTable (m+1)) (hA : 0<growingDensityPinnedTableCapacity W r x.1 r) :
    growingDensityPinnedFixedTableBranchMass W r false q y x =
      growingDensityPinnedTransverseCommonFactor W r q x *
        ∑ s,growingDensityPinnedTransverseSignWeight W r q y x s *
          growingDensityPinnedFixedSignBranchRatio W r (kernelPathSignEquiv (m+1) s) q y x := by
  unfold growingDensityPinnedFixedTableBranchMass
  rw [← Fintype.sum_equiv (kernelPathSignEquiv (m+1)) _ _ (fun _ ↦ rfl),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [growingDensityPinnedFixedSignTableWeight_distinguished_eq_ratio hW r (kernelPathSignEquiv (m+1) s)
    q y x hA hq hq' D hD hy,growingDensityPinnedTransverseTableWeight_eq_signWeight]
  ring

end NHBandPoisson
