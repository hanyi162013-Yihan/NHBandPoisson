module

public import NHBandPoisson.GrowingDensityPinnedTransverseScoreWidthRate

/-! Transfer representation for both deletion branches. The marked row may
lie anywhere, including the first or last vertex. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {m : ℕ} (branch : Bool)

def probeBranchInteriorTransfer (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (j : Fin m) : Matrix (Fin 2) (Fin 2) ℝ :=
  let i := j.succ.castSucc
  let o := growingDensityPinnedColumnOwner r j.succ
  let A := growingDensityPinnedTableCapacity W r x.1
  fun l s ↦ ((x.2 (if s=0 then i else j.succ.succ) o:ℝ)/W) *
    maskedReferenceLocalMinor Finset.univ (y j.castSucc) (y j.succ)
      (growingDensityPinnedReferenceBeta W r branch A i) q
      (kernelIncomingSlots l ∪ kernelOutgoingSlots s)

theorem probeBranchInteriorTransfer_eq_local (W : ℕ) (r : Fin (m+2))
    (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1))
    (s : Fin (m+1) → Fin 2) (j : Fin m) :
    probeBranchInteriorTransfer branch W r q y x j (s j.castSucc) (s j.succ) =
      growingDensityPinnedFixedSignMarkFactor W r (kernelPathSignEquiv (m+1) s) x j.succ *
        growingDensityPinnedFixedSignRowFactor W r branch (growingDensityPinnedTableCapacity W r x.1)
          q y (kernelPathSignEquiv (m+1) s) j.succ.castSucc := by
  unfold probeBranchInteriorTransfer growingDensityPinnedFixedSignMarkFactor
    growingDensityPinnedFixedSignRowFactor
  rw [kernelPathInterior_slots,openPathSlots_interior,
    show j.succ.castSucc=j.castSucc.succ from (Fin.succ_castSucc j).symm,openPathIncidentLog_succ,
    show j.castSucc.succ=j.succ.castSucc from Fin.succ_castSucc j,
    openPathIncidentLog_castSucc,kernelPathSignEquiv_apply_val]

theorem probeBranchInteriorTransfer_off (W : ℕ) (r : Fin (m+2))
    (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (j : Fin m)
    (h : j.succ.castSucc ≠ r) (l s : Fin 2) :
    probeBranchInteriorTransfer branch W r q y x j l s =
      growingDensityPinnedTransverseInteriorTransfer W r q y x j l s := by
  unfold probeBranchInteriorTransfer growingDensityPinnedTransverseInteriorTransfer
  rw [kernelInteriorTransfer_eq_local]
  simp only [growingDensityPinnedReferenceBeta,h,false_and,ite_false]
  split_ifs <;> rfl

def probeBranchStart (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (s : Fin 2) : ℝ :=
  let e : Fin (m+1) := 0
  let A := growingDensityPinnedTableCapacity W r x.1
  ((x.2 (if s=0 then e.castSucc else e.succ) (growingDensityPinnedColumnOwner r e):ℝ)/W) *
    maskedReferenceLocalMinor (openPathSlots (0 : Fin (m+2))) 0 (y 0)
      (growingDensityPinnedReferenceBeta W r branch A 0) q (kernelOutgoingSlots s)

def probeBranchEnd (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (s : Fin 2) : ℝ :=
  let A := growingDensityPinnedTableCapacity W r x.1
  maskedReferenceLocalMinor (openPathSlots (Fin.last (m+1))) (y (Fin.last m)) 0
    (growingDensityPinnedReferenceBeta W r branch A (Fin.last (m+1))) q (kernelIncomingSlots s)

def probeBranchSignWeight (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (s : Fin (m+1) → Fin 2) : ℝ :=
  growingDensityTransferSignWeight (probeBranchStart branch W r q y x)
    (probeBranchEnd branch W r q y x) (probeBranchInteriorTransfer branch W r q y x) s

def probeBranchCommonFactor (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (x : KernelFullTable (m+1)) : ℝ :=
  growingDensityPinnedTableReferenceWeight W r q x *
    growingDensityPinnedReferenceBranchFactor W r branch (growingDensityPinnedTableCapacity W r x.1)

theorem probeBranchTableWeight_eq_signWeight (W : ℕ) (r : Fin (m+2))
    (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (s : Fin (m+1) → Fin 2) :
    growingDensityPinnedFixedSignTableWeight W r branch (kernelPathSignEquiv (m+1) s) q y x =
      probeBranchCommonFactor branch W r q x *
      probeBranchSignWeight branch W r q y x s := by
  let κ := kernelPathSignEquiv (m+1) s
  let A := growingDensityPinnedTableCapacity W r x.1
  let M := growingDensityPinnedFixedSignMarkFactor W r κ x
  let L := growingDensityPinnedFixedSignRowFactor W r branch A q y κ
  let H := probeBranchCommonFactor branch W r q x
  have hStart : probeBranchStart branch W r q y x (s 0)=M 0*L 0 := by
    unfold probeBranchStart M L growingDensityPinnedFixedSignMarkFactor
      growingDensityPinnedFixedSignRowFactor
    rw [kernelPathStart_slots,openPathIncidentLog_start,
      show (0:Fin (m+2))=(0:Fin (m+1)).castSucc from rfl,openPathIncidentLog_castSucc,
      kernelPathSignEquiv_apply_val]
  have hEnd : probeBranchEnd branch W r q y x (s (Fin.last m))=L (Fin.last (m+1)) := by
    unfold probeBranchEnd L growingDensityPinnedFixedSignRowFactor
    rw [kernelPathEnd_slots,openPathIncidentLog_end,← Fin.succ_last,openPathIncidentLog_succ]
  have hT : (∏ j : Fin m,probeBranchInteriorTransfer branch W r q y x j
      (s j.castSucc) (s j.succ)) = ∏ j : Fin m,M j.succ*L j.succ.castSucc :=
    Finset.prod_congr rfl fun j _ ↦ probeBranchInteriorTransfer_eq_local branch W r q y x s j
  have hWeight : probeBranchSignWeight branch W r q y x s=(∏ e,M e)*(∏ i,L i) := by
    unfold probeBranchSignWeight growingDensityTransferSignWeight
    rw [hStart,hEnd,hT,Finset.prod_mul_distrib]
    rw [Fin.prod_univ_succ M,Fin.prod_univ_castSucc L,
      Fin.prod_univ_succ (fun b ↦ L b.castSucc),Fin.castSucc_zero]
    ring
  rw [hWeight]
  unfold growingDensityPinnedFixedSignTableWeight growingDensityPinnedFixedSignTableFactor
    probeBranchCommonFactor
  change growingDensityPinnedTableReferenceWeight W r q x *
      (growingDensityPinnedReferenceBranchFactor W r branch A*(∏ e,M e)*(∏ i,L i))=
    growingDensityPinnedTableReferenceWeight W r q x * growingDensityPinnedReferenceBranchFactor W r branch A *
      ((∏ e,M e)*(∏ i,L i))
  ring

theorem probeBranch_mass_eq
    (W : ℕ) (r : Fin (m+2)) (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) :
    growingDensityPinnedFixedTableBranchMass W r branch q y x =
      probeBranchCommonFactor branch W r q x *
        ∑ s,probeBranchSignWeight branch W r q y x s := by
  unfold growingDensityPinnedFixedTableBranchMass
  rw [← Fintype.sum_equiv (kernelPathSignEquiv (m+1)) _ _ (fun _ ↦ rfl),Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ probeBranchTableWeight_eq_signWeight branch W r q y x s

theorem probeBranchSignFactors_nonneg {W m : ℕ} (r : Fin (m+2))
    (q D : ℝ) (hq : 0≤q) (hq' : q≤1) (hD : 0≤D) (y : Fin (m+1) → ℝ)
    (hy : ∀ e,|y e|≤D) (x : KernelFullTable (m+1)) :
    (∀ i,0≤probeBranchStart branch W r q y x i) ∧
      (∀ i,0≤probeBranchEnd branch W r q y x i) ∧
      (∀ a i j,0≤probeBranchInteriorTransfer branch W r q y x a i j) := by
  let A := growingDensityPinnedTableCapacity W r x.1
  have hRow (s : Fin (m+1) → Fin 2) (i : Fin (m+2)) :
      0≤growingDensityPinnedFixedSignRowFactor W r branch A q y (kernelPathSignEquiv (m+1) s) i :=
    (by positivity : 0≤Real.exp (-3*D)/3).trans
      (growingDensityPinnedFixedSignRowFactor_bounds W r branch A q D hq hq' hD y hy _ i).1
  refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun a i j ↦ ?_⟩
  · let s : Fin (m+1) → Fin 2 := fun _ ↦ i
    have h : probeBranchStart branch W r q y x (s 0) =
        growingDensityPinnedFixedSignMarkFactor W r (kernelPathSignEquiv (m+1) s) x 0 *
          growingDensityPinnedFixedSignRowFactor W r branch A q y (kernelPathSignEquiv (m+1) s) 0 := by
      unfold probeBranchStart growingDensityPinnedFixedSignMarkFactor
        growingDensityPinnedFixedSignRowFactor
      rw [kernelPathStart_slots,openPathIncidentLog_start,
        show (0:Fin (m+2))=(0:Fin (m+1)).castSucc from rfl,openPathIncidentLog_castSucc,
        kernelPathSignEquiv_apply_val]
    change 0≤probeBranchStart branch W r q y x (s 0)
    rw [h]
    exact mul_nonneg (by unfold growingDensityPinnedFixedSignMarkFactor; positivity) (hRow s 0)
  · let s : Fin (m+1) → Fin 2 := fun _ ↦ i
    have h : probeBranchEnd branch W r q y x (s (Fin.last m)) =
        growingDensityPinnedFixedSignRowFactor W r branch A q y (kernelPathSignEquiv (m+1) s) (Fin.last (m+1)) := by
      unfold probeBranchEnd growingDensityPinnedFixedSignRowFactor
      rw [kernelPathEnd_slots,openPathIncidentLog_end,← Fin.succ_last,openPathIncidentLog_succ]
    change 0≤probeBranchEnd branch W r q y x (s (Fin.last m))
    rw [h]
    exact hRow s _
  · let s (z : Fin (m+1)) := if z=a.castSucc then i else j
    have hNe : a.succ≠a.castSucc := by simp [Fin.ext_iff]
    rw [show i=s a.castSucc by simp [s],show j=s a.succ by simp [s,hNe],
      probeBranchInteriorTransfer_eq_local]
    exact mul_nonneg (by unfold growingDensityPinnedFixedSignMarkFactor; positivity) (hRow s _)

end NHBandPoisson

