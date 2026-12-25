module

public import NHBandPoisson.CrossoverRankOneRegularCoefficientMatrix
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Conjugation of the regular coefficients is accompanied by a
diagonal phase change on the site-edge operator. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

local notation "V" => Fin 5 → ℝ
local notation "E" => ℂ × V
local notation "F" => Fin 9 → ℂ

def crossoverRankOneLocalAngularReflection : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.piCongrRight (fun j : Fin 5 ↦
    if j.val<3 then ContinuousLinearEquiv.refl ℝ ℝ else ContinuousLinearEquiv.neg ℝ)

def crossoverRankOneLocalPhaseReflection (u : ℂˣ) : E ≃L[ℝ] E :=
  (Complex.conjCLE.trans ((ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=ℂ)) u)).prodCongr
    crossoverRankOneLocalAngularReflection

def crossoverRankOneCoefficientPhase (u : ℂ) (c : Fin 9) : ℂ :=
  let d := crossoverRankOneRegularTermTemplate 0 c
  (if d.rowSite then u else 1)*(if d.colSite then u else 1)⁻¹

def crossoverRankOneCoefficientConjugation (u : ℂ) : F →L[ℝ] F :=
  ContinuousLinearMap.pi fun c ↦ crossoverRankOneCoefficientPhase u c •
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj c))

theorem crossoverRankOneCoefficientConjugation_apply (u : ℂ) (v : F) (c : Fin 9) :
    crossoverRankOneCoefficientConjugation u v c=crossoverRankOneCoefficientPhase u c*conj (v c) := rfl

theorem crossoverRankOneLocalPhaseReflection_apply (u : ℂˣ) (z : E) :
    crossoverRankOneLocalPhaseReflection u z =
      ((u:ℂ)*conj z.1,crossoverRankOneLocalAngularReflection z.2) := rfl

theorem crossoverRankOneLocalAngularReflection_apply (v : V) (j : Fin 5) :
    crossoverRankOneLocalAngularReflection v j=if j.val<3 then v j else -v j := by
  by_cases h : j.val<3 <;> simp [crossoverRankOneLocalAngularReflection,h]

theorem conj_crossoverRankOneAngularFactor (p x : ℝ) :
    conj (crossoverRankOneAngularFactor p x)=crossoverRankOneAngularFactor (-p) (-x) := by
  simp only [crossoverRankOneAngularFactor,map_div₀,map_add,map_one,map_ofNat,← Complex.exp_conj,
    map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  simp only [neg_mul,mul_neg,neg_neg]

theorem crossoverRankOneRegularCoefficients_phaseReflection (u : ℂˣ) (hu : ‖(u:ℂ)‖=1) :
    crossoverRankOneRegularCoefficients ∘ crossoverRankOneLocalPhaseReflection u =
      crossoverRankOneCoefficientConjugation (u:ℂ) ∘ crossoverRankOneRegularCoefficients := by
  funext z c
  rcases z with ⟨a,v⟩
  have hf (j : Fin 5) : crossoverRankOneLocalAngularReflection v j=if j.val<3 then v j else -v j :=
    crossoverRankOneLocalAngularReflection_apply v j
  have hN : Complex.normSq ((u:ℂ)*conj a)=Complex.normSq a := by
    simp only [Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_conj,hu,one_mul]
  have hU : (u:ℂ)*conj (u:ℂ)=1 := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
  have hInv : conj (u:ℂ)=(u:ℂ)⁻¹ := inv_eq_of_mul_eq_one_right hU |>.symm
  have hP (y : ℝ) : conj (Complex.exp (-Complex.I*(y:ℂ)))=Complex.exp (-Complex.I*((-y:ℝ):ℂ)) := by
    simp only [← Complex.exp_conj,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
    congr 1
    ring
  have hP' (y : ℝ) : conj (Complex.exp (-(Complex.I*(y:ℂ))))=Complex.exp (Complex.I*(y:ℂ)) := by
    simpa only [neg_mul,mul_neg,Complex.ofReal_neg,neg_neg] using hP y
  simp only [Function.comp_apply,crossoverRankOneLocalPhaseReflection_apply,crossoverRankOneCoefficientConjugation_apply]
  fin_cases c <;> simp [crossoverRankOneRegularCoefficients,hf,crossoverRankOneCoefficientPhase,
    crossoverRankOneRegularTermTemplate,ginibreRingScalarDeterminantTerms,hN,
    conj_crossoverRankOneAngularFactor,hP',hInv,mul_assoc,mul_comm,mul_left_comm]

theorem crossoverRankOneIteratedDeriv_phaseReflection (u : ℂˣ) (hu : ‖(u:ℂ)‖=1) (a : ℂ)
    (d : ℕ) (hd : d≤3) (v : Fin d → V) :
    iteratedFDeriv ℝ d crossoverRankOneRegularCoefficients ((u:ℂ)*conj a,0)
        (fun i ↦ (0,crossoverRankOneLocalAngularReflection (v i))) =
      crossoverRankOneCoefficientConjugation (u:ℂ)
        (iteratedFDeriv ℝ d crossoverRankOneRegularCoefficients (a,0) (fun i ↦ (0,v i))) := by
  let e := crossoverRankOneLocalPhaseReflection u
  let L := crossoverRankOneCoefficientConjugation (u:ℂ)
  let f : E → F := crossoverRankOneRegularCoefficients
  have h := e.iteratedFDerivWithin_comp_right f (s:=Set.univ) uniqueDiffOn_univ
    (x:=(a,0)) (Set.mem_univ _) d
  simp only [Set.preimage_univ,iteratedFDerivWithin_univ] at h
  rw [show f ∘ e=L ∘ f from crossoverRankOneRegularCoefficients_phaseReflection u hu] at h
  have hf : ContDiffAt ℝ 3 f (a,0) :=
    contDiffAt_crossoverRankOneRegularCoefficients (a,0) (by simp)
  rw [L.iteratedFDeriv_comp_left hf (by exact_mod_cast hd)] at h
  have he : e (a,0)=((u:ℂ)*conj a,0) := by simp [e,crossoverRankOneLocalPhaseReflection_apply]
  have hV (i : Fin d) : e ((0:ℂ),v i) = (0,crossoverRankOneLocalAngularReflection (v i)) := by
    simp [e,crossoverRankOneLocalPhaseReflection_apply]
  have hh := congrArg (fun g : E [×d]→L[ℝ] F ↦ g (fun i ↦ (0,v i))) h
  simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearEquiv.coe_coe,Function.comp_apply,he,hV,f,L] using hh.symm

theorem crossoverRankOneRegularLinearCoefficients_phaseReflection (u : ℂˣ) (hu : ‖(u:ℂ)‖=1)
    (a : ℂ) (v : V) :
    crossoverRankOneRegularLinearCoefficients ((u:ℂ)*conj a) (crossoverRankOneLocalAngularReflection v) =
      crossoverRankOneCoefficientConjugation (u:ℂ) (crossoverRankOneRegularLinearCoefficients a v) := by
  have h := crossoverRankOneIteratedDeriv_phaseReflection u hu a 1 (by norm_num) (fun _ ↦ v)
  simpa only [iteratedFDeriv_one_apply,crossoverRankOneRegularLinearCoefficients] using h

theorem crossoverRankOneRegularQuadraticCoefficients_phaseReflection (u : ℂˣ) (hu : ‖(u:ℂ)‖=1)
    (a : ℂ) (v : V) :
    crossoverRankOneRegularQuadraticCoefficients ((u:ℂ)*conj a) (crossoverRankOneLocalAngularReflection v) =
      crossoverRankOneCoefficientConjugation (u:ℂ) (crossoverRankOneRegularQuadraticCoefficients a v) := by
  unfold crossoverRankOneRegularQuadraticCoefficients
  rw [crossoverRankOneIteratedDeriv_phaseReflection u hu a 2 (by norm_num) (fun _ ↦ v),map_smul]

theorem crossoverRankOneLocalIncrement_angle_neg {l : ℕ} (b y : Fin (l+1) → ℝ) (i : Fin (l+1)) :
    crossoverRankOneLocalIncrement b (-y) i =
      crossoverRankOneLocalAngularReflection (crossoverRankOneLocalIncrement b y i) := by
  ext j
  fin_cases j <;> simp [crossoverRankOneLocalAngularReflection_apply,crossoverRankOneLocalIncrement]

end NHBandPoisson
