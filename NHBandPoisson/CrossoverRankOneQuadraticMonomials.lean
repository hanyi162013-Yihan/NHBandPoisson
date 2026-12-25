module

public import NHBandPoisson.CrossoverRankOneLocalQuadraticCoefficients

/-! The regular Taylor terms are linear combinations of local
increment monomials, with continuous coefficients in the bulk parameter. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverRankOneLocalBasis (r : Fin 5) : ℂ×(Fin 5 → ℝ) :=
  (0,Pi.single r 1)

def crossoverRankOneLocalLinearMonomial (a : ℂ) (r : Fin 5) : Fin 9 → ℂ :=
  fderiv ℝ crossoverRankOneRegularCoefficients (a,0) (crossoverRankOneLocalBasis r)

def crossoverRankOneLocalQuadraticMonomial (a : ℂ) (r : Fin 2 → Fin 5) : Fin 9 → ℂ :=
  (1/2:ℝ) • iteratedFDeriv ℝ 2 crossoverRankOneRegularCoefficients (a,0)
    (fun j ↦ crossoverRankOneLocalBasis (r j))

theorem sum_crossoverRankOneLocalBasis (v : Fin 5 → ℝ) :
    (∑ j, v j • crossoverRankOneLocalBasis j)=((0:ℂ),v) := by
  apply Prod.ext
  · simp [crossoverRankOneLocalBasis,Prod.fst_sum]
  · ext j
    simp [crossoverRankOneLocalBasis,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,
      mul_ite,Finset.sum_ite_eq]

theorem crossoverRankOneRegularLinearCoefficients_eq_sum (a : ℂ) (v : Fin 5 → ℝ) (j : Fin 9) :
    crossoverRankOneRegularLinearCoefficients a v j =
      ∑ r, crossoverRankOneLocalLinearMonomial a r j*(v r:ℂ) := by
  unfold crossoverRankOneRegularLinearCoefficients crossoverRankOneLocalLinearMonomial
  rw [← sum_crossoverRankOneLocalBasis, map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_smul]
    simp [Complex.real_smul,mul_comm]

theorem crossoverRankOneRegularQuadraticCoefficients_eq_sum (a : ℂ) (v : Fin 5 → ℝ) (j : Fin 9) :
    crossoverRankOneRegularQuadraticCoefficients a v j =
      ∑ r : Fin 2 → Fin 5, crossoverRankOneLocalQuadraticMonomial a r j*
        ((v (r 0)*v (r 1):ℝ):ℂ) := by
  let D := iteratedFDeriv ℝ 2 crossoverRankOneRegularCoefficients (a,0)
  have hExpand := D.toMultilinearMap.map_sum (fun (_ : Fin 2) (r : Fin 5) ↦
    v r • crossoverRankOneLocalBasis r)
  change D (fun _ ↦ ∑ r, v r • crossoverRankOneLocalBasis r)=
    ∑ r : Fin 2 → Fin 5, D (fun i ↦ v (r i) • crossoverRankOneLocalBasis (r i)) at hExpand
  simp only [sum_crossoverRankOneLocalBasis] at hExpand
  change ((1/2:ℝ) • D (fun _ ↦ (0,v))) j=_
  rw [hExpand,Finset.smul_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [D.map_smul_univ,Fin.prod_univ_two]
  simp only [Pi.smul_apply,Complex.real_smul]
  change _=_*_
  unfold crossoverRankOneLocalQuadraticMonomial D
  simp [Pi.smul_apply,Complex.real_smul,mul_comm]
  ring

theorem continuous_crossoverRankOneLocalLinearMonomial (r : Fin 5) (j : Fin 9) :
    Continuous (fun a ↦ crossoverRankOneLocalLinearMonomial a r j) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  have h := (contDiffAt_crossoverRankOneRegularCoefficients (a,0) (by simp)).continuousAt_fderiv
    (by norm_num : (3:WithTop ℕ∞)≠0)
  have hA : Continuous (fun x : ℂ ↦ (x,(0:Fin 5 → ℝ))) := by fun_prop
  have hF := h.comp (f:=fun x : ℂ ↦ (x,(0:Fin 5 → ℝ))) (x:=a) hA.continuousAt
  unfold crossoverRankOneLocalLinearMonomial
  exact (continuousAt_apply j _).comp (hF.clm_apply continuousAt_const)

theorem continuous_crossoverRankOneLocalQuadraticMonomial (r : Fin 2 → Fin 5) (j : Fin 9) :
    Continuous (fun a ↦ crossoverRankOneLocalQuadraticMonomial a r j) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  have h := (contDiffAt_crossoverRankOneRegularCoefficients (a,0) (by simp)).continuousAt_iteratedFDeriv
    (by norm_num : (2:WithTop ℕ∞)≤3)
  have hA : Continuous (fun x : ℂ ↦ (x,(0:Fin 5 → ℝ))) := by fun_prop
  have hEval : Continuous (fun F : (ℂ×(Fin 5 → ℝ)) [×2]→L[ℝ] (Fin 9 → ℂ) ↦
      F (fun j ↦ crossoverRankOneLocalBasis (r j))) := by fun_prop
  have hF := hEval.continuousAt.comp
    (h.comp (f:=fun x : ℂ ↦ (x,(0:Fin 5 → ℝ))) (x:=a) hA.continuousAt)
  unfold crossoverRankOneLocalQuadraticMonomial
  have hZ : ContinuousAt (fun a : ℂ ↦ (1/2:ℝ) •
      iteratedFDeriv ℝ 2 crossoverRankOneRegularCoefficients (a,0)
        (fun i ↦ crossoverRankOneLocalBasis (r i))) a := hF.const_smul (1/2:ℝ)
  exact (continuousAt_apply j _).comp hZ

end NHBandPoisson
