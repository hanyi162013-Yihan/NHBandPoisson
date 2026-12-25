module

public import NHBandPoisson.GrowingDensityPinnedPrefactor
public import NHBandPoisson.GrowingDensityCoordinateIBP
public import NHBandPoisson.KernelLocalDerivative

/-! Differentiability and uniform coordinate slope for the actual pinned
table prefactors. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem sum_mul_openPathCoordinateShift {n : ℕ} (c y : Fin n → ℝ)
    (j : Fin n) (s : ℝ) :
    ∑ i, c i*openPathCoordinateShift y j s i = (∑ i, c i*y i)+c j*s := by
  have h (i : Fin n) : c i*openPathCoordinateShift y j s i = c i*y i+if i=j then c j*s else 0 := by
    by_cases hi : i=j
    · subst i
      simp [openPathCoordinateShift_at, mul_add]
    · rw [openPathCoordinateShift_off y s hi, ite_eq_right hi, add_zero]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem openPathIncidentLog_coordinate {n : ℕ} (f : Fin n → Fin (n+1))
    (y : Fin n → ℝ) (i : Fin n) (j : Fin (n+1)) (s : ℝ) :
    openPathIncidentLog f (openPathCoordinateShift y i s) j =
      openPathIncidentLog f y j+(if f i=j then 1 else 0)*s := by
  simpa only [openPathIncidentLog, ite_mul, one_mul, zero_mul] using
    sum_mul_openPathCoordinateShift (fun e ↦ if f e=j then (1:ℝ) else 0) y i s

theorem differentiableAt_openPathVertexRatio_coordinate {n : ℕ} (y : Fin n → ℝ)
    (i : Fin n) (j : Fin (n+1)) (s : ℝ) :
    DifferentiableAt ℝ (fun t ↦ openPathVertexRatio (openPathCoordinateShift y i t) j) s := by
  have hY (e : Fin n) : DifferentiableAt ℝ (fun t ↦ openPathCoordinateShift y i t e) s := by
    by_cases h : e=i
    · subst e
      simpa only [openPathCoordinateShift_at, id_eq] using ((hasDerivAt_id s).const_add (y i)).differentiableAt
    · simp_rw [openPathCoordinateShift_off y _ h]
      exact differentiableAt_const _
  have hL (e : Fin n) : DifferentiableAt ℝ (fun t ↦
      if e.succ=j then Real.exp (-openPathCoordinateShift y i t e) else 0) s := by
    split
    · exact (hY e).neg.exp
    · exact differentiableAt_const _
  have hR (e : Fin n) : DifferentiableAt ℝ (fun t ↦
      if e.castSucc=j then Real.exp (openPathCoordinateShift y i t e) else 0) s := by
    split
    · exact (hY e).exp
    · exact differentiableAt_const _
  unfold openPathVertexRatio openPathVertexLeft openPathVertexRight
  exact ((differentiableAt_const (1:ℝ)).add (DifferentiableAt.fun_sum fun e _ ↦ hL e)).add
    (DifferentiableAt.fun_sum fun e _ ↦ hR e)

theorem differentiableAt_growingDensityPinnedBranchPrefactor_coordinate {W n : ℕ}
    (r : Fin (n+1)) (transverse : Bool) (q : ℝ) (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    DifferentiableAt ℝ (fun t ↦ growingDensityPinnedBranchPrefactor W r transverse q
      (openPathCoordinateShift y i t)) s := by
  let X (t : ℝ) := openPathCoordinateShift y i t
  have hE : DifferentiableAt ℝ (fun t ↦ growingDensityPinnedMassExponent r (X t)) s := by
    unfold growingDensityPinnedMassExponent
    have h (j : Fin n) : DifferentiableAt ℝ (fun t ↦
        if j.val < r.val then X t j else -X t j) s := by
      have hY : DifferentiableAt ℝ (fun t ↦ X t j) s := by
        by_cases hji : j=i
        · subst j
          simpa only [X, openPathCoordinateShift_at, id_eq] using ((hasDerivAt_id s).const_add (y i)).differentiableAt
        · simp_rw [X, openPathCoordinateShift_off y _ hji]
          exact differentiableAt_const _
      split
      · exact hY
      · exact hY.neg
    exact (DifferentiableAt.fun_sum fun j _ ↦ h j).div_const 2
  have hMass : DifferentiableAt ℝ (fun t ↦ growingDensityPinnedMassFactor r (X t)) s :=
    hE.exp.mul (differentiableAt_openPathVertexRatio_coordinate y i r s)
  have hLocal (κ : OpenPathEdgeAssignment n) (A : Fin (n+1) → ℕ) (j : Fin (n+1)) :
      DifferentiableAt ℝ (fun t ↦ growingDensityPinnedFixedSignRowFactor W r transverse A q (X t) κ j) s := by
    unfold growingDensityPinnedFixedSignRowFactor X
    simp_rw [openPathIncidentLog_coordinate]
    exact differentiableAt_maskedReferenceLocalMinor _ _ ⟨1,one_mem_openPathSlots j⟩ _ _ _ _ _ _ s
  unfold growingDensityPinnedBranchPrefactor
  refine hMass.mul (DifferentiableAt.fun_sum fun κ _ ↦ ?_)
  unfold growingDensityPinnedFixedSignTableNormalizer
  refine DifferentiableAt.fun_sum fun T _ ↦ ?_
  unfold growingDensityPinnedFixedSignTableWeight growingDensityPinnedFixedSignTableFactor
  exact (differentiableAt_const _).mul ((differentiableAt_const _).mul
    (DifferentiableAt.fun_finsetProd fun j _ ↦ hLocal κ _ j))

theorem differentiableAt_log_growingDensityPinnedBranchPrefactor_coordinate {W n : ℕ}
    (hW : 2 ≤ W) (r : Fin (n+1)) (transverse : Bool) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q ≤ 1-δ) (hWide : 12 ≤ δ*(W:ℝ))
    (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    DifferentiableAt ℝ (fun t ↦ Real.log (growingDensityPinnedBranchPrefactor W r transverse q
      (openPathCoordinateShift y i t))) s :=
  (differentiableAt_growingDensityPinnedBranchPrefactor_coordinate r transverse q y i s).log
    (growingDensityPinnedBranchPrefactor_pos hW r transverse hq hδ hq' hWide _).ne'

theorem growingDensityPartialDeriv_eq_coordinate_deriv {n : ℕ}
    (i : Fin (n+1)) (F : (Fin (n+1) → ℝ) → ℝ) (y : Fin (n+1) → ℝ)
    (hF : DifferentiableAt ℝ (fun t ↦ F (openPathCoordinateShift y i t)) 0) :
    growingDensityPartialDeriv i F y = deriv (fun t ↦ F (openPathCoordinateShift y i t)) 0 := by
  let f (t : ℝ) := F (openPathCoordinateShift y i t)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
  have hShift (s t : ℝ) (z : Fin n → ℝ) :
      openPathCoordinateShift (e.symm (t,z)) i (s-t) = e.symm (s,z) := by
    ext j
    by_cases hj : j=i
    · subst j
      simp only [openPathCoordinateShift_at,e,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_apply_same]
      ring
    · obtain ⟨j',hj'⟩ := Fin.exists_succAbove_eq hj
      rw [openPathCoordinateShift_off _ _ hj, ← hj']
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_apply_succAbove]
  have hEq (s : ℝ) : openPathCoordinateShift y i (s-(e y).1) = e.symm (s,(e y).2) := by
    have hh := hShift s (e y).1 (e y).2
    rwa [Prod.mk.eta, e.symm_apply_apply] at hh
  have hDiff : HasDerivAt f (deriv f 0) 0 := hF.hasDerivAt
  have hAt : HasDerivAt f (deriv f 0) ((e y).1-(e y).1) := by rwa [sub_self]
  have hComp := hAt.comp (h := fun s : ℝ ↦ s-(e y).1) (h₂ := f) (e y).1
    ((hasDerivAt_id (e y).1).sub_const (e y).1)
  simp only [Function.comp_def, mul_one, f, hEq] at hComp
  change deriv (fun s ↦ F (e.symm (s,(e y).2))) (e y).1 = deriv f 0
  exact hComp.deriv

theorem abs_growingDensityPartialDeriv_log_pinnedBranchPrefactor_le {W n : ℕ}
    (hW : 2 ≤ W) (r : Fin (n+2)) (transverse : Bool) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q ≤ 1-δ) (hWide : 12 ≤ δ*(W:ℝ))
    (y : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    |growingDensityPartialDeriv i (fun x ↦ Real.log (growingDensityPinnedBranchPrefactor W r transverse q x)) y| ≤ 20 := by
  let f (t : ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r transverse q (openPathCoordinateShift y i t))
  have hPoint (s : ℝ) : |f s-f 0| ≤ 20*|s| := by
    let x := openPathCoordinateShift y i s
    have h := log_growingDensityPinnedBranchPrefactor_coordinate_sub_le hW r transverse hq hδ hq' hWide y i s
    have h' := log_growingDensityPinnedBranchPrefactor_coordinate_sub_le hW r transverse hq hδ hq' hWide x i (-s)
    have hInv : openPathCoordinateShift x i (-s) = y := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [x, openPathCoordinateShift_at]
      · rw [openPathCoordinateShift_off x _ hj]
        exact openPathCoordinateShift_off y s hj
    rw [hInv,abs_neg] at h'
    unfold f
    rw [openPathCoordinateShift_zero]
    exact abs_le.mpr ⟨by linarith only [h], h'⟩
  have h := norm_deriv_le_of_lip' (f := f) (x₀ := 0) (show (0:ℝ) ≤ 20 by norm_num)
    (Filter.Eventually.of_forall fun u ↦ by
      simpa only [Real.norm_eq_abs,sub_zero] using hPoint u)
  rw [Real.norm_eq_abs] at h
  rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y
    (differentiableAt_log_growingDensityPinnedBranchPrefactor_coordinate hW r transverse hq hδ hq'
      hWide y i 0)]
  exact h

end NHBandPoisson
