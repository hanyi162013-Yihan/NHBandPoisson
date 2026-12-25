module

public import NHBandPoisson.JointPhaseDetLaurent

/-! Independent angles for the relative bonds induce prefix phases on
the vertices, with the phase at the first vertex set to one. -/

@[expose] public section

open scoped NNReal ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhasePrefixUnit (θ : Fin n → PhaseAngleCircle) (j : Fin (n+1)) : ℂ :=
  ∏ e, if e.val<j.val then phaseOnAngle (θ e) else 1

theorem norm_pathPhasePrefixUnit (θ : Fin n → PhaseAngleCircle) (j : Fin (n+1)) :
    ‖pathPhasePrefixUnit θ j‖=1 := by
  unfold pathPhasePrefixUnit
  rw [norm_prod]
  exact Finset.prod_eq_one (fun e _ ↦ by by_cases h : e.val<j.val <;> simp [h])

theorem nnnorm_pathPhasePrefixUnit (θ : Fin n → PhaseAngleCircle) (j : Fin (n+1)) :
    ‖pathPhasePrefixUnit θ j‖₊=1 :=
  NNReal.eq (norm_pathPhasePrefixUnit θ j)

@[simp] theorem pathPhasePrefixUnit_zero (θ : Fin n → PhaseAngleCircle) :
    pathPhasePrefixUnit θ 0=1 := by
  simp [pathPhasePrefixUnit]

theorem pathPhasePrefixUnit_succ (θ : Fin n → PhaseAngleCircle) (j : Fin n) :
    pathPhasePrefixUnit θ j.succ=pathPhasePrefixUnit θ j.castSucc*phaseOnAngle (θ j) := by
  unfold pathPhasePrefixUnit
  have h (e : Fin n) : (if e.val<j.succ.val then phaseOnAngle (θ e) else 1)=
      (if e.val<j.castSucc.val then phaseOnAngle (θ e) else 1)*(if e=j then phaseOnAngle (θ e) else 1) := by
    by_cases he : e=j
    · subst e
      simp
    · have hv : e.val≠j.val := fun h ↦ he (Fin.ext h)
      have hEq : e.val<j.succ.val ↔ e.val<j.castSucc.val := by
        simp only [Fin.val_succ,Fin.val_castSucc]
        omega
      simp only [he,ite_false,mul_one,hEq]
  rw [Finset.prod_congr rfl (fun e _ ↦ h e),Finset.prod_mul_distrib]
  simp

theorem pathPhaseRelative_prefixUnit (θ : Fin n → PhaseAngleCircle) (e : Fin n) :
    pathPhaseRelative (pathPhasePrefixUnit θ) e=phaseOnAngle (θ e) := by
  unfold pathPhaseRelative
  rw [pathPhasePrefixUnit_succ,← mul_assoc,mul_comm (conj (pathPhasePrefixUnit θ e.castSucc)),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pathPhasePrefixUnit,one_pow,Complex.ofReal_one,one_mul]

theorem sum_mul_pathPhasePrefixUnit (v : Fin (n+1) → ℂ) (θ : Fin n → PhaseAngleCircle) :
    (∑ j, v j*pathPhasePrefixUnit θ j)=phaseCirclePrefixMultiplier (v 0) (fun e ↦ v e.succ) θ := by
  rw [Fin.sum_univ_succ]
  simp only [pathPhasePrefixUnit_zero,mul_one,phaseCirclePrefixMultiplier]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  unfold pathPhasePrefixUnit phaseCirclePrefix
  apply Finset.prod_congr rfl
  intro f _
  have hf : f.val<e.succ.val ↔ f≤e := by
    change f.val<e.val+1 ↔ f.val≤e.val
    omega
  simp only [hf]

end NHBandPoisson
