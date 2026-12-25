module

public import NHBandPoisson.KernelTableTransfer
public import NHBandPoisson.KernelInteriorDirectional
public import NHBandPoisson.KernelLocalDerivative

/-! Positivity and relative derivative bounds for the actual transfer
factors hold even if a selected cell is empty. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W m : ℕ}

theorem one_notMem_kernelIncomingSlots (s : Fin 2) : 1 ∉ kernelIncomingSlots s := by
  unfold kernelIncomingSlots
  split <;> simp

theorem one_notMem_kernelOutgoingSlots (s : Fin 2) : 1 ∉ kernelOutgoingSlots s := by
  unfold kernelOutgoingSlots
  split <;> simp

theorem exists_maskedLocalWeight_derivative (J E : Finset (Fin 3)) (hJ : 1 ∈ J) (hE : 1 ∉ E)
    (x y u v β q c : ℝ) (hβ : 0 ≤ β) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    ∃ D : ℝ, HasDerivAt
      (fun s : ℝ ↦ c*maskedReferenceLocalMinor J (x+u*s) (y+v*s) β q E) D 0 ∧
      |D| ≤ 7*(|u|+|v|)*(c*maskedReferenceLocalMinor J x y β q E) := by
  let f (s : ℝ) := maskedReferenceLocalMinor J (x+u*s) (y+v*s) β q E
  have hf : DifferentiableAt ℝ f 0 := differentiableAt_maskedReferenceLocalMinor J E ⟨1,hJ⟩ _ _ _ _ _ _ _
  refine ⟨c*deriv f 0,hf.hasDerivAt.const_mul c,?_⟩
  rw [abs_mul,abs_of_nonneg hc,mul_left_comm (7*(|u|+|v|))]
  exact mul_le_mul_of_nonneg_left (abs_deriv_maskedReferenceLocalMinor_le J E hJ hE x y u v β q hβ hq) hc

noncomputable def kernelTableInteriorVariation (W : ℕ) (q : ℝ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (j : Fin m) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := j.succ.castSucc
  kernelInteriorDirectional q ((kernelFullRowCapacity W x.1 b : ℝ)/W)
    ((x.2 b b : ℝ)/W) ((x.2 j.succ.succ b : ℝ)/W) (y j.castSucc) (y j.succ)

theorem hasDerivAt_kernelTableInterior (W : ℕ) (q : ℝ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (j : Fin m) (i k : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ kernelTableInterior W q (fun e ↦ y e+s) x j i k)
      (kernelTableInteriorVariation W q y x j i k) 0 :=
  hasDerivAt_kernelInteriorTransfer _ _ _ _ _ _ _ _

theorem kernelTableInterior_nonneg (q : ℝ) (hq : 0 ≤ q) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (j : Fin m) (i k : Fin 2) :
    0 ≤ kernelTableInterior W q y x j i k := by
  unfold kernelTableInterior
  rw [kernelInteriorTransfer_eq_local]
  apply mul_nonneg
  · split <;> positivity
  · exact (maskedReferenceLocalMinor_pos _ (Finset.mem_univ _) _ _ (by positivity) hq
      (by simp [one_notMem_kernelIncomingSlots,one_notMem_kernelOutgoingSlots])).le

theorem abs_kernelTableInteriorVariation_le (q : ℝ) (hq : 0 ≤ q) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (j : Fin m) (i k : Fin 2) :
    |kernelTableInteriorVariation W q y x j i k| ≤ 14*kernelTableInterior W q y x j i k := by
  let b := j.succ.castSucc
  let A := kernelFullRowCapacity W x.1 b
  let E := kernelIncomingSlots i ∪ kernelOutgoingSlots k
  let c : ℝ := if k=0 then (x.2 b b : ℝ)/W else (x.2 j.succ.succ b : ℝ)/W
  let β : ℝ := 3*(W : ℝ)/A
  have hc : 0 ≤ c := by unfold c; split <;> positivity
  have hE : (1 : Fin 3) ∉ E := by simp [E,one_notMem_kernelIncomingSlots,one_notMem_kernelOutgoingSlots]
  have hEq (s : ℝ) :
      kernelTableInterior W q (fun e ↦ y e+s) x j i k =
        c*maskedReferenceLocalMinor Finset.univ (y j.castSucc+1*s) (y j.succ+1*s) β q E := by
    unfold kernelTableInterior
    rw [kernelInteriorTransfer_eq_local,one_mul]
  obtain ⟨D,hDer,hD⟩ := exists_maskedLocalWeight_derivative _ _ (Finset.mem_univ _) hE
    (y j.castSucc) (y j.succ) 1 1 β q c (by unfold β; positivity) hq hc
  have hE0 : kernelTableInterior W q y x j i k =
      c*maskedReferenceLocalMinor Finset.univ (y j.castSucc) (y j.succ) β q E := by
    simpa only [mul_zero,add_zero] using hEq 0
  have hU := (hasDerivAt_kernelTableInterior W q y x j i k).unique
    (show HasDerivAt (fun s : ℝ ↦ kernelTableInterior W q (fun e ↦ y e+s) x j i k) D 0 from by
      simpa only [hEq] using hDer)
  rw [hU,hE0]
  norm_num at hD
  exact hD

theorem kernelTableStart_nonneg (a d : Fin W) (z : ℂ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (s : Fin 2) : 0 ≤ kernelTableStart a d z y x s := by
  unfold kernelTableStart
  exact mul_nonneg (by positivity) (maskedReferenceLocalMinor_pos _ (one_mem_openPathSlots _) _ _
    (kernelReferenceBeta_nonneg _ _ _ _) (sq_nonneg _) (one_notMem_kernelOutgoingSlots s)).le

theorem kernelTableEnd_nonneg (a d : Fin W) (z : ℂ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (s : Fin 2) : 0 ≤ kernelTableEnd a d z y x s := by
  unfold kernelTableEnd
  exact (maskedReferenceLocalMinor_pos _ (one_mem_openPathSlots _) _ _
    (kernelReferenceBeta_nonneg _ _ _ _) (sq_nonneg _) (one_notMem_kernelIncomingSlots s)).le

theorem exists_kernelTableStart_derivative (a d : Fin W) (z : ℂ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (s : Fin 2) :
    ∃ D : ℝ, HasDerivAt (fun t : ℝ ↦ kernelTableStart a d z (fun e ↦ y e+t) x s) D 0 ∧
      |D| ≤ 7*kernelTableStart a d z y x s := by
  unfold kernelTableStart
  obtain ⟨D,hD,hBound⟩ := exists_maskedLocalWeight_derivative _ _ (one_mem_openPathSlots _)
    (one_notMem_kernelOutgoingSlots s) 0 (y 0) 0 1 _ (‖z‖^2) _
    (kernelReferenceBeta_nonneg a d (kernelFullRowCapacity W x.1) 0) (sq_nonneg ‖z‖)
    (show (0 : ℝ) ≤ (x.2 (if s=0 then 0 else (0 : Fin (m+1)).succ) 0 : ℝ)/W by positivity)
  exact ⟨D,by simpa using hD,by simpa using hBound⟩

theorem exists_kernelTableEnd_derivative (a d : Fin W) (z : ℂ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (s : Fin 2) :
    ∃ D : ℝ, HasDerivAt (fun t : ℝ ↦ kernelTableEnd a d z (fun e ↦ y e+t) x s) D 0 ∧
      |D| ≤ 7*kernelTableEnd a d z y x s := by
  unfold kernelTableEnd
  obtain ⟨D,hD,hBound⟩ := exists_maskedLocalWeight_derivative _ _ (one_mem_openPathSlots _)
    (one_notMem_kernelIncomingSlots s) (y (Fin.last m)) 0 1 0 _ (‖z‖^2) 1
    (kernelReferenceBeta_nonneg a d (kernelFullRowCapacity W x.1) (Fin.last (m+1)))
    (sq_nonneg ‖z‖) zero_le_one
  exact ⟨D,by simpa using hD,by simpa using hBound⟩

end NHBandPoisson
