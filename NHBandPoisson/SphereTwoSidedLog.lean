module

public import NHBandPoisson.SphereDirectionalLog
public import NHBandPoisson.MatrixSquareMassProducts
public import Mathlib.MeasureTheory.Integral.Prod

/-! The average logarithmic size of a two-sided sphere projection
controls the logarithmic Frobenius norm. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {W : ℕ}

noncomputable def sphereCoordinateLog (j : Fin W) : ℝ :=
  ∫ v, Real.log ‖v j‖ ∂kernelSphereLaw (Fin W)

noncomputable def twoSidedDirectionLog (M : Matrix (Fin W) (Fin W) ℂ)
    (u v : Fin W → ℂ) : ℝ :=
  Real.log ‖directionInner u (M*ᵥv)‖

theorem exists_row_mass_ge_average (j : Fin W) (M : Matrix (Fin W) (Fin W) ℂ) :
    ∃ i : Fin W, matrixSquareMass M≤(W : ℝ)*directionLengthSq (fun k ↦ conj (M i k)) := by
  have hW : (0:ℝ)<W := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  by_contra! h
  have hRow (i : Fin W) : directionLengthSq (fun k ↦ conj (M i k))<matrixSquareMass M/(W : ℝ) :=
    (lt_div_iff₀ hW).mpr (by simpa only [mul_comm] using h i)
  have H : (∑ i : Fin W, directionLengthSq (fun k ↦ conj (M i k))) <
      ∑ _i : Fin W, matrixSquareMass M/(W : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨j,Finset.mem_univ j⟩ (fun i _ ↦ hRow i)
  have hMass : (∑ i : Fin W, directionLengthSq (fun k ↦ conj (M i k)))=matrixSquareMass M := by
    simp only [directionLengthSq,Complex.norm_conj,matrixSquareMass]
    exact Finset.sum_comm
  rw [hMass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hW.ne'] at H
  exact lt_irrefl _ H

theorem directionInner_conj_row (M : Matrix (Fin W) (Fin W) ℂ) (i : Fin W) (v : Fin W → ℂ) :
    directionInner (fun k ↦ conj (M i k)) v=(M*ᵥv) i := by
  simp [directionInner,Matrix.mulVec,dotProduct]

theorem log_sqrt_matrixSquareMass_le_twoSidedDirection (j : Fin W) (M : Matrix (Fin W) (Fin W) ℂ)
    (hM : 0<matrixSquareMass M)
    (hInt : Integrable (fun p : (Fin W → ℂ) × (Fin W → ℂ) ↦ twoSidedDirectionLog M p.1 p.2)
      ((kernelSphereLaw (Fin W)).prod (kernelSphereLaw (Fin W)))) :
    Real.log (Real.sqrt (matrixSquareMass M)) ≤
      (∫ p, twoSidedDirectionLog M p.1 p.2 ∂((kernelSphereLaw (Fin W)).prod (kernelSphereLaw (Fin W))))+
        (Real.log (Real.sqrt (W : ℝ))-2*sphereCoordinateLog j) := by
  let ν := kernelSphereLaw (Fin W)
  let C := sphereCoordinateLog j
  obtain ⟨i,hi⟩ := exists_row_mass_ge_average j M
  let r (k : Fin W) := conj (M i k)
  have hr : 0<directionLengthSq r := by
    by_contra! h
    have hW : (0:ℝ)≤W := by positivity
    exact (not_le_of_gt hM) (hi.trans (mul_nonpos_of_nonneg_of_nonpos hW h))
  obtain ⟨hNZ,hRI,hR⟩ := kernelSphereLaw_log_projection j r hr
  let L (v : Fin W → ℂ) := Real.log ‖directionInner r v‖
  have hL : Integrable (fun v ↦ L v+C) ν := hRI.add (integrable_const C)
  have hBound : ∀ᵐ v ∂ν, L v+C≤∫ u, twoSidedDirectionLog M u v ∂ν := by
    filter_upwards [hNZ] with v hv
    let t := M*ᵥv
    have hEntry : 0<‖t i‖ := norm_pos_iff.mpr (by rwa [directionInner_conj_row] at hv)
    have hSq : ‖t i‖^2≤directionLengthSq t :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖t k‖) (Finset.mem_univ i)
    have ht : 0<directionLengthSq t := (sq_pos_of_pos hEntry).trans_le hSq
    have hNorm : ‖t i‖≤Real.sqrt (directionLengthSq t) := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [Real.sq_sqrt ht.le]; exact hSq)
    have hI := (kernelSphereLaw_log_projection j t ht).2.2
    have hEq : (fun u ↦ twoSidedDirectionLog M u v)=(fun u ↦ Real.log ‖directionInner t u‖) := by
      funext u
      unfold twoSidedDirectionLog t
      rw [norm_directionInner_comm]
    rw [hEq,hI]
    unfold L
    rw [directionInner_conj_row]
    exact add_le_add (Real.log_le_log hEntry hNorm) le_rfl
  have hE : Real.log (Real.sqrt (directionLengthSq r))+2*C≤
      ∫ p, twoSidedDirectionLog M p.1 p.2 ∂ν.prod ν := by
    rw [integral_prod_symm _ hInt]
    have h := integral_mono_ae hL hInt.integral_prod_right hBound
    have hMap : (∫ v, L v+C ∂ν)=Real.log (Real.sqrt (directionLengthSq r))+2*C := by
      rw [integral_add hRI (integrable_const C),hR,integral_const]
      simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      unfold C sphereCoordinateLog
      ring
    exact hMap ▸ h
  have hF : Real.log (Real.sqrt (matrixSquareMass M))≤
      Real.log (Real.sqrt (W : ℝ))+Real.log (Real.sqrt (directionLengthSq r)) := by
    rw [← Real.log_mul (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)))
      (Real.sqrt_ne_zero'.mpr hr),← Real.sqrt_mul (by positivity : (0 : ℝ)≤W)]
    exact Real.log_le_log (Real.sqrt_pos_of_pos hM) (Real.sqrt_le_sqrt hi)
  change _ ≤ _+(Real.log (Real.sqrt (W : ℝ))-2*C)
  linarith

end NHBandPoisson
