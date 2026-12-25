module

public import NHBandPoisson.KernelLocalTransfer
public import NHBandPoisson.PathTransferContraction

/-! The orientation sum of an actual allocation table as a transfer product. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W m : ℕ}

noncomputable def kernelTableStart (a d : Fin W) (z : ℂ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (s : Fin 2) : ℝ :=
  ((x.2 (if s=0 then (0 : Fin (m+2)) else (0 : Fin (m+1)).succ) 0 : ℕ) : ℝ)/W *
    maskedReferenceLocalMinor (openPathSlots (0 : Fin (m+2))) 0 (y 0)
      (kernelReferenceBeta a d (kernelFullRowCapacity W x.1) 0) (‖z‖^2) (kernelOutgoingSlots s)

noncomputable def kernelTableEnd (a d : Fin W) (z : ℂ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (s : Fin 2) : ℝ :=
  maskedReferenceLocalMinor (openPathSlots (Fin.last (m+1))) (y (Fin.last m)) 0
    (kernelReferenceBeta a d (kernelFullRowCapacity W x.1) (Fin.last (m+1))) (‖z‖^2)
      (kernelIncomingSlots s)

noncomputable def kernelTableInterior (W : ℕ) (q : ℝ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (j : Fin m) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := j.succ.castSucc
  kernelInteriorTransfer q ((kernelFullRowCapacity W x.1 b : ℝ)/W)
    ((x.2 b b : ℝ)/W) ((x.2 j.succ.succ b : ℝ)/W) (y j.castSucc) (y j.succ)

theorem openPathIncidentLog_start (y : Fin (m+1) → ℝ) :
    openPathIncidentLog Fin.succ y 0 = 0 := by
  unfold openPathIncidentLog
  exact Finset.sum_eq_zero fun e _ ↦ by simp [Fin.succ_ne_zero]

theorem openPathIncidentLog_end (y : Fin (m+1) → ℝ) :
    openPathIncidentLog Fin.castSucc y (Fin.last (m+1)) = 0 := by
  unfold openPathIncidentLog
  exact Finset.sum_eq_zero fun e _ ↦ by simp

/-- All dependence on the interior rows of a fixed allocation table is
through the ordered product of its two-by-two transfer factors. -/
theorem kernelReferenceSignSum_eq_transfer (a d : Fin W) (z : ℂ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) :
    kernelReferenceSignSum a d z y x = kernelForcedEndpointFactor a d x.1 *
      ((kernelTableStart a d z y x ᵥ* (List.ofFn (kernelTableInterior W (‖z‖^2) y x)).prod) ⬝ᵥ
        kernelTableEnd a d z y x) := by
  rw [kernelReferenceSignSum_eq_unrestricted,← sum_pathWeight_eq_transfer]
  congr 1
  apply (Fintype.sum_equiv (kernelPathSignEquiv (m+1)) _ _ ?_).symm
  intro s
  let κ := kernelPathSignEquiv (m+1) s
  let A := kernelFullRowCapacity W x.1
  let q := ‖z‖^2
  let M (e : Fin (m+1)) := (x.2 (κ.val e) e.castSucc : ℝ)/W
  let L (b : Fin (m+2)) := maskedReferenceLocalMinor (openPathSlots b)
    (openPathIncidentLog Fin.succ y b) (openPathIncidentLog Fin.castSucc y b) (kernelReferenceBeta a d A b)
    q (kernelOrientationSlots κ b)
  have hStart : kernelTableStart a d z y x (s 0) = M 0*L 0 := by
    unfold kernelTableStart M L
    rw [kernelPathStart_slots, openPathIncidentLog_start,
      show (0 : Fin (m+2))=(0 : Fin (m+1)).castSucc from rfl,openPathIncidentLog_castSucc,
      kernelPathSignEquiv_apply_val]
  have hEnd : kernelTableEnd a d z y x (s (Fin.last m)) = L (Fin.last (m+1)) := by
    unfold kernelTableEnd L
    rw [kernelPathEnd_slots,openPathIncidentLog_end,
      ← Fin.succ_last,openPathIncidentLog_succ]
  have hInterior (j : Fin m) :
      kernelTableInterior W q y x j (s j.castSucc) (s j.succ) = M j.succ*L j.succ.castSucc := by
    have hn : (j.succ.castSucc,a) ≠ (Fin.last (m+1),d) := by
      intro h
      exact pathBond_castSucc_ne_last j.succ (congrArg Prod.fst h)
    unfold kernelTableInterior M L
    rw [kernelInteriorTransfer_eq_local,kernelPathInterior_slots,openPathSlots_interior,
      show j.succ.castSucc=j.castSucc.succ from (Fin.succ_castSucc j).symm,
      openPathIncidentLog_succ,
      show j.castSucc.succ=j.succ.castSucc from Fin.succ_castSucc j,
      openPathIncidentLog_castSucc,kernelReferenceBeta,ite_eq_right hn,
      kernelPathSignEquiv_apply_val]
    by_cases hs : s j.succ=0
    · rw [ite_eq_left hs,ite_eq_left hs]
    · rw [ite_eq_right hs,ite_eq_right hs]
  have hProd : (∏ j : Fin m, kernelTableInterior W q y x j (s j.castSucc) (s j.succ)) =
      ∏ j : Fin m, M j.succ*L j.succ.castSucc := Finset.prod_congr rfl fun j _ ↦ hInterior j
  change (kernelTableStart a d z y x (s 0) * (∏ j : Fin m,
    kernelTableInterior W q y x j (s j.castSucc) (s j.succ))) * kernelTableEnd a d z y x (s (Fin.last m)) =
    (∏ e, M e)*(∏ b, L b)
  rw [hProd,Finset.prod_mul_distrib]
  rw [hStart,hEnd,Fin.prod_univ_succ M,Fin.prod_univ_castSucc L,
    Fin.prod_univ_succ (fun b ↦ L b.castSucc),Fin.castSucc_zero]
  ring

end NHBandPoisson
