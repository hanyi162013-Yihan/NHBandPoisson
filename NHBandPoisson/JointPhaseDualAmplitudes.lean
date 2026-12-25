module

public import NHBandPoisson.JointPathRankOneAmplitude

/-! The dual amplitude basis obtained by weighted prefix sums. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

def pathPhaseCutIndicator (e : Fin n) (i : Fin (n+1)) : ℂ :=
  if i.val≤e.val then 1 else 0

noncomputable def pathPhaseCutMassFraction (u : Fin (n+1) → ℝ) (e : Fin n) : ℂ :=
  (∑ i, (u i:ℂ)*pathPhaseCutIndicator e i)/(∑ i, (u i:ℂ))

noncomputable def pathPhaseDualEdgeVector (u : Fin (n+1) → ℝ) (e : Fin n) (i : Fin (n+1)) : ℂ :=
  (Real.sqrt (u i):ℂ)*(pathPhaseCutIndicator e i-pathPhaseCutMassFraction u e)

theorem dotProduct_pathPhaseDualEdgeVector_line (u : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (e : Fin n) :
    pathPhaseDualEdgeVector u e ⬝ᵥ (fun i ↦ (Real.sqrt (u i):ℂ))=0 := by
  have h (i : Fin (n+1)) : pathPhaseDualEdgeVector u e i*(Real.sqrt (u i):ℂ)=
      (u i:ℂ)*(pathPhaseCutIndicator e i-pathPhaseCutMassFraction u e) := by
    unfold pathPhaseDualEdgeVector
    rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (hu i).le]
  unfold dotProduct
  simp only [h,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  have hμ : (∑ i, (u i:ℂ))≠0 := by
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty).ne'
  unfold pathPhaseCutMassFraction
  field_simp
  ring

theorem dotProduct_pathPhaseDualEdgeVector_edge (u : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (e f : Fin n) :
    pathPhaseDualEdgeVector u e ⬝ᵥ pathPhaseLeftEdgeVector u f=if e=f then 1 else 0 := by
  have h (i : Fin (n+1)) : pathPhaseDualEdgeVector u e i*pathPhaseLeftEdgeVector u f i=
      (pathPhaseCutIndicator e i-pathPhaseCutMassFraction u e)*pathEdgeDifferenceVector f i := by
    unfold pathPhaseDualEdgeVector pathPhaseLeftEdgeVector
    have hs : (Real.sqrt (u i):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (hu i)).ne'
    field_simp
  unfold dotProduct
  simp only [h,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,sum_pathEdgeDifferenceVector,mul_zero,sub_zero]
  have hne : f.succ≠f.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_succ,Fin.val_castSucc] at hv
    omega
  have hD (i : Fin (n+1)) : pathEdgeDifferenceVector f i=
      (if i=f.castSucc then (1:ℂ) else 0)-(if i=f.succ then 1 else 0) := by
    by_cases h₀ : i=f.castSucc
    · subst i
      simp [pathEdgeDifferenceVector,hne.symm]
    · by_cases h₁ : i=f.succ <;> simp [pathEdgeDifferenceVector,h₀,h₁,hne]
  simp only [hD,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,pathPhaseCutIndicator,Fin.val_succ,Fin.val_castSucc]
  by_cases hef : e=f
  · subst f
    simp
  · have hv : e.val≠f.val := fun h ↦ hef (Fin.ext h)
    by_cases hfe : f.val≤e.val
    · have h₁ : f.val+1≤e.val := by omega
      simp [hef,hfe,h₁]
    · have h₁ : ¬f.val+1≤e.val := by omega
      simp [hef,hfe,h₁]

theorem dotProduct_pathPhaseDualEdgeVector_incident (u : Fin (n+1) → ℝ) (j : Fin (n+1))
    (v : Fin (n+1) → ℂ) (hS : ∀ i, ¬OpenAdjacent j i → v i=0)
    (hL : (fun i ↦ (Real.sqrt (u i):ℂ)) ⬝ᵥ v=0) (e : Fin n) :
    pathPhaseDualEdgeVector u e ⬝ᵥ v=
      if j=e.succ then (Real.sqrt (u e.castSucc):ℂ)*v e.castSucc
      else if j=e.castSucc then -((Real.sqrt (u e.succ):ℂ)*v e.succ) else 0 := by
  unfold dotProduct at hL ⊢
  have h (i : Fin (n+1)) : pathPhaseDualEdgeVector u e i*v i=
      (if i.val≤e.val then (Real.sqrt (u i):ℂ)*v i else 0)-
      pathPhaseCutMassFraction u e*((Real.sqrt (u i):ℂ)*v i) := by
    unfold pathPhaseDualEdgeVector pathPhaseCutIndicator
    split_ifs <;> ring
  simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum,hL,mul_zero,sub_zero]
  exact sum_openPathPrefix_eq_incident j _ (fun i hi ↦ by simp [hS i hi]) hL e

end NHBandPoisson
