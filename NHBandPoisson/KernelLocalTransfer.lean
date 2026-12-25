module

public import NHBandPoisson.KernelPathOrientation
public import NHBandPoisson.KernelInteriorTransfer

/-! The transfer entries are the local determinant factors multiplied by
the occupancy of the selected outgoing cell. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W m : ℕ}

def kernelIncomingSlots (s : Fin 2) : Finset (Fin 3) :=
  if s=0 then ∅ else {0}

def kernelOutgoingSlots (s : Fin 2) : Finset (Fin 3) :=
  if s=0 then {2} else ∅

theorem kernelPathStart_slots (s : Fin (m+1) → Fin 2) :
    kernelOrientationSlots (kernelPathSignEquiv (m+1) s) 0 = kernelOutgoingSlots (s 0) := by
  ext i
  fin_cases i
  · simpa [kernelOutgoingSlots,apply_ite (fun t : Finset (Fin 3) ↦ (0 : Fin 3) ∈ t)] using
      zero_notMem_kernelOrientationSlots_start (kernelPathSignEquiv (m+1) s)
  · simpa [kernelOutgoingSlots,apply_ite (fun t : Finset (Fin 3) ↦ (1 : Fin 3) ∈ t)] using
      center_notMem_kernelOrientationSlots (kernelPathSignEquiv (m+1) s) 0
  · simpa [kernelOutgoingSlots,apply_ite (fun t : Finset (Fin 3) ↦ (2 : Fin 3) ∈ t)] using
      two_mem_kernelPathSignSlots_iff s 0

theorem kernelPathEnd_slots (s : Fin (m+1) → Fin 2) :
    kernelOrientationSlots (kernelPathSignEquiv (m+1) s) (Fin.last (m+1)) =
      kernelIncomingSlots (s (Fin.last m)) := by
  ext i
  fin_cases i
  · simpa [kernelIncomingSlots,← Fin.succ_last,apply_ite (fun t : Finset (Fin 3) ↦ (0 : Fin 3) ∈ t)] using
      zero_mem_kernelPathSignSlots_iff s (Fin.last m)
  · simpa [kernelIncomingSlots,apply_ite (fun t : Finset (Fin 3) ↦ (1 : Fin 3) ∈ t)] using
      center_notMem_kernelOrientationSlots (kernelPathSignEquiv (m+1) s) (Fin.last (m+1))
  · simpa [kernelIncomingSlots,apply_ite (fun t : Finset (Fin 3) ↦ (2 : Fin 3) ∈ t)] using
      two_notMem_kernelOrientationSlots_end (kernelPathSignEquiv (m+1) s)

theorem kernelPathInterior_slots (s : Fin (m+1) → Fin 2) (j : Fin m) :
    kernelOrientationSlots (kernelPathSignEquiv (m+1) s) j.succ.castSucc =
      kernelIncomingSlots (s j.castSucc) ∪ kernelOutgoingSlots (s j.succ) := by
  ext i
  fin_cases i
  · have h := zero_mem_kernelPathSignSlots_iff s j.castSucc
    rw [Fin.succ_castSucc] at h
    simpa [kernelIncomingSlots,kernelOutgoingSlots,
      apply_ite (fun t : Finset (Fin 3) ↦ (0 : Fin 3) ∈ t)] using h
  · simpa [kernelIncomingSlots,kernelOutgoingSlots,
      apply_ite (fun t : Finset (Fin 3) ↦ (1 : Fin 3) ∈ t)] using
      center_notMem_kernelOrientationSlots (kernelPathSignEquiv (m+1) s) j.succ.castSucc
  · simpa [kernelIncomingSlots,kernelOutgoingSlots,
      apply_ite (fun t : Finset (Fin 3) ↦ (2 : Fin 3) ∈ t)] using
      two_mem_kernelPathSignSlots_iff s j.succ

theorem openPathSlots_interior (j : Fin m) :
    openPathSlots (n := m+1) j.succ.castSucc = Finset.univ := by
  ext i
  have h : j.val+1<m+1 := by have := j.isLt; omega
  fin_cases i <;> simp [openPathSlots,h]

theorem maskedLocalShare_univ (x y : ℝ) (i : Fin 3) :
    maskedLocalShare Finset.univ x y i = shareNumerator x y i / neighborhoodRatio x y := by
  have h : (∑ j : Fin 3, shareNumerator x y j) = neighborhoodRatio x y := by
    rw [Fin.sum_univ_three]
    norm_num [shareNumerator,neighborhoodRatio]
    ring
  simp only [maskedLocalShare,maskedShareNumerator,Finset.mem_univ,ite_true,h]

theorem maskedReferenceLocalMinor_univ (x y β q : ℝ) (E : Finset (Fin 3)) :
    maskedReferenceLocalMinor Finset.univ x y β q E =
      (∏ j ∈ E, shareRootRatio x y j) *
        (1 + (β*q*(1/neighborhoodRatio x y)-1) * ∑ j ∈ E, maskedLocalShare Finset.univ x y j) := by
  have hTotal : (∑ j : Fin 3, maskedLocalShare Finset.univ x y j)=1 := by
    simp only [maskedLocalShare_univ,← Finset.sum_div]
    have hs : (∑ j : Fin 3, shareNumerator x y j) = neighborhoodRatio x y := by
      rw [Fin.sum_univ_three]
      norm_num [shareNumerator,neighborhoodRatio]
      ring
    rw [hs,div_self (neighborhoodRatio_pos x y).ne']
  have hComp := Finset.sum_compl_add_sum E (maskedLocalShare Finset.univ x y)
  rw [hTotal] at hComp
  have hOne : maskedLocalShare Finset.univ x y 1 = 1/neighborhoodRatio x y := by
    rw [maskedLocalShare_univ]
    simp [shareNumerator]
  unfold maskedReferenceLocalMinor
  rw [hOne]
  congr 1
  linarith only [hComp]

/-- At an interior row the two adjacent signs determine the residual
minor, and the outgoing sign selects its marked occupancy. -/
theorem kernelInteriorTransfer_eq_local (W A : ℕ) (q bPlus bMinus x y : ℝ)
    (i j : Fin 2) :
    kernelInteriorTransfer q ((A : ℝ)/W) bPlus bMinus x y i j =
      (if j=0 then bPlus else bMinus) *
      maskedReferenceLocalMinor Finset.univ x y (3*(W : ℝ)/A) q
        (kernelIncomingSlots i ∪ kernelOutgoingSlots j) := by
  have hβ : 3*q/((A : ℝ)/W) = 3*(W : ℝ)/A*q := by rw [div_div_eq_mul_div]; ring
  have hExp : (y-x)/2 = -x/2+y/2 := by ring
  fin_cases i <;> fin_cases j <;>
    norm_num [kernelInteriorTransfer, kernelIncomingSlots,kernelOutgoingSlots,
      maskedReferenceLocalMinor_univ, maskedLocalShare_univ, shareNumerator, shareRootRatio,
      hβ, hExp, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_pair, Finset.prod_pair,
      ← Real.exp_add]

end NHBandPoisson
