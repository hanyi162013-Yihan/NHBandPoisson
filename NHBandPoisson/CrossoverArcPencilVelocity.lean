module

public import NHBandPoisson.CrossoverArcPinnedCompanion
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The two parameter velocities in the restriction pencil are
ratios of bordered determinants. A determinant with one zero column
has a derivative obtained by differentiating just that column. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem hasDerivAt_det_of_zero_column {F : ℂ→M} {F' : M} (s : ℂ) (j : I)
    (hF : ∀ i k, HasDerivAt (fun z ↦ F z i k) (F' i k) s)
    (hZero : ∀ i, F s i j=0) :
    HasDerivAt (fun z ↦ (F z).det)
      (Matrix.updateCol (F s) j (fun i ↦ F' i j)).det s := by
  have hPerm (π : Equiv.Perm I) :
      HasDerivAt (fun z ↦ ∏ i, F z (π i) i)
        (F' (π j) j*(∏ i∈Finset.univ.erase j, F s (π i) i)) s := by
    have hProd : DifferentiableAt ℂ (fun z ↦ ∏ i∈Finset.univ.erase j, F z (π i) i) s :=
      DifferentiableAt.fun_finsetProd fun i _ ↦ (hF (π i) i).differentiableAt
    convert (hF (π j) j).mul hProd.hasDerivAt using 1
    · funext z
      exact (Finset.mul_prod_erase Finset.univ (fun i ↦ F z (π i) i) (Finset.mem_univ j)).symm
    · simp [hZero]
  simp only [Matrix.det_apply']
  refine (HasDerivAt.fun_sum (u:=Finset.univ) fun π _ ↦ (hPerm π).const_mul _).congr_deriv ?_
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i ↦ Matrix.updateCol (F s) j (fun r ↦ F' r j) (π i) i) (Finset.mem_univ j)]
  simp only [Matrix.updateCol_apply]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

def crossoverArcPinnedCofactor (Y Q D : M) (j : I) : ℂ :=
  (Matrix.updateCol (Y*Q) j (fun i ↦ (D*Q) i j)).det

theorem crossoverArcPinnedCofactor_smul (Y Q D : M) (j : I) (v : ℂ) :
    crossoverArcPinnedCofactor Y Q (v • D) j=v*crossoverArcPinnedCofactor Y Q D j := by
  unfold crossoverArcPinnedCofactor
  rw [Matrix.smul_mul]
  exact Matrix.det_updateCol_smul _ _ _ _

@[simp] theorem crossoverArcPinnedCofactor_zero (Y Q : M) (j : I) :
    crossoverArcPinnedCofactor Y Q 0 j=0 := by
  simpa only [zero_smul,zero_mul] using crossoverArcPinnedCofactor_smul Y Q 0 j 0

theorem crossoverArcPinnedCofactor_sub_smul (Y Q B G : M) (j : I) (v : ℂ) :
    crossoverArcPinnedCofactor Y Q (B-v • G) j=
      crossoverArcPinnedCofactor Y Q B j-v*crossoverArcPinnedCofactor Y Q G j := by
  unfold crossoverArcPinnedCofactor
  rw [Matrix.sub_mul,Matrix.smul_mul]
  have h : (fun i ↦ (B*Q-v • (G*Q)) i j)=
      (fun i ↦ (B*Q) i j)+(-v) • (fun i ↦ (G*Q) i j) := by
    funext i
    simp [Matrix.sub_apply, Matrix.smul_apply,sub_eq_add_neg]
  rw [h,Matrix.det_updateCol_add,Matrix.det_updateCol_smul]
  ring

def crossoverArcPinnedCurve (Y B G C : M) (u : ℂ→ℂ) (t : ℂ) : M :=
  Y+t • B-(u t-u 0) • G-(t*(u t-u 0)) • C

theorem hasDerivAt_det_crossoverArcPinnedCurve (Y Q B G C : M) (j : I) (u : ℂ→ℂ) (v : ℂ)
    (hQ : Q.det=1) (hPin : ∀ i, (Y*Q) i j=0) (hu : HasDerivAt u v 0) :
    HasDerivAt (fun t ↦ (crossoverArcPinnedCurve Y B G C u t).det)
      (crossoverArcPinnedCofactor Y Q B j-v*crossoverArcPinnedCofactor Y Q G j) 0 := by
  let F (t : ℂ) := crossoverArcPinnedCurve Y B G C u t*Q
  have hF₀ : F 0=Y*Q := by simp [F,crossoverArcPinnedCurve]
  have hLinear (i k : I) :
      HasDerivAt (fun t ↦ F t i k) (((B-v • G)*Q) i k) 0 := by
    have h₁ := (hasDerivAt_id (0:ℂ)).mul_const ((B*Q) i k)
    have h₂ := (hu.sub_const (u 0)).mul_const ((G*Q) i k)
    have h₃ : HasDerivAt (fun t ↦ t*(u t-u 0)) 0 0 := by
      simpa only [id_eq,sub_self,mul_zero,zero_mul,add_zero] using
        (hasDerivAt_id (0:ℂ)).fun_mul (hu.sub_const (u 0))
    have h := ((h₁.const_add ((Y*Q) i k)).fun_sub h₂).fun_sub (h₃.mul_const ((C*Q) i k))
    simpa only [F,crossoverArcPinnedCurve,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
      Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,id_eq,one_mul,
      zero_mul,sub_zero] using h
  have hDet := hasDerivAt_det_of_zero_column 0 j hLinear (by rwa [hF₀])
  rw [hF₀] at hDet
  change HasDerivAt (fun t ↦ (crossoverArcPinnedCurve Y B G C u t*Q).det)
    (crossoverArcPinnedCofactor Y Q (B-v • G) j) 0 at hDet
  simp only [Matrix.det_mul,hQ,mul_one,crossoverArcPinnedCofactor_sub_smul] at hDet
  exact hDet

theorem crossoverArcPinnedCurve_velocity (Y Q B G C : M) (j : I) (u : ℂ→ℂ) (v : ℂ)
    (hQ : Q.det=1) (hPin : ∀ i, (Y*Q) i j=0) (hu : HasDerivAt u v 0)
    (hZero : ∀ᶠ t in 𝓝 (0:ℂ), (crossoverArcPinnedCurve Y B G C u t).det=0)
    (hDen : crossoverArcPinnedCofactor Y Q G j≠0) :
    v=crossoverArcPinnedCofactor Y Q B j/crossoverArcPinnedCofactor Y Q G j := by
  have hD := hasDerivAt_det_crossoverArcPinnedCurve Y Q B G C j u v hQ hPin hu
  have hD₀ : HasDerivAt (fun t ↦ (crossoverArcPinnedCurve Y B G C u t).det) 0 0 :=
    (hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq hZero
  have hEq := hD.unique hD₀
  exact (eq_div_iff hDen).mpr (sub_eq_zero.mp hEq).symm

end NHBandPoisson
