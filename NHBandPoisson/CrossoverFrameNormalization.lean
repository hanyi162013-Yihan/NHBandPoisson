module

public import NHBandPoisson.CrossoverPathFunctional
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A continuous positive frame path stays positive under mean-mass
normalization, and the normalized frame has integral equal to the
identity. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "J" => Icc (0:ℝ) 1

private def crossoverMatrixEntry (i j : Fin k) : M →L[ℂ] ℂ :=
  ({ toFun := fun A ↦ A i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : M →ₗ[ℂ] ℂ).toContinuousLinearMap

theorem crossoverMatrixPathIntegral_eq_intervalIntegral (P : ℝ → M)
    (hP : IntervalIntegrable P volume 0 1) :
    crossoverMatrixPathIntegral P=∫ s in (0:ℝ)..1, P s := by
  ext i j
  exact (crossoverMatrixEntry i j).intervalIntegral_comp_comm hP

private def crossoverMatrixQuadratic (v : Fin k → ℂ) : M →L[ℂ] ℂ :=
  ({ toFun := fun A ↦ star v ⬝ᵥ (A *ᵥ v)
     map_add' := fun A B ↦ by simp only [Matrix.add_mulVec,dotProduct_add]
     map_smul' := fun c A ↦ by simp only [Matrix.smul_mulVec,dotProduct_smul,RingHom.id_apply] } :
    M →ₗ[ℂ] ℂ).toContinuousLinearMap

theorem crossoverMatrixPathIntegral_posDef (P : ℝ → M) (hP : ContinuousOn P J)
    (hPos : ∀ s∈J, (P s).PosDef) : (crossoverMatrixPathIntegral P).PosDef := by
  have hPI : IntervalIntegrable P volume 0 1 := hP.intervalIntegrable_of_Icc zero_le_one
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change star (∫ s in (0:ℝ)..1, P s j i)=(∫ s in (0:ℝ)..1, P s i j)
    rw [Complex.star_def,← intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro s hs
    have he := congrArg (fun A : M ↦ A i j) (hPos s (by rwa [uIcc_of_le zero_le_one] at hs)).isHermitian.eq
    exact he
  · intro v hv
    let Q := crossoverMatrixQuadratic v
    have hQ : ContinuousOn (fun s ↦ Q (P s)) J := Q.continuous.comp_continuousOn hP
    have hQI : IntervalIntegrable (fun s ↦ Q (P s)) volume 0 1 := hQ.intervalIntegrable_of_Icc zero_le_one
    have hQpos (s : ℝ) (hs : s∈J) : 0<Q (P s) := (hPos s hs).dotProduct_mulVec_pos hv
    change 0<Q (crossoverMatrixPathIntegral P)
    rw [crossoverMatrixPathIntegral_eq_intervalIntegral P hPI,← Q.intervalIntegral_comp_comm hPI]
    apply Complex.pos_iff.mpr
    constructor
    · change 0<Complex.reCLM (∫ s in (0:ℝ)..1, Q (P s))
      rw [← Complex.reCLM.intervalIntegral_comp_comm hQI]
      apply intervalIntegral.integral_pos zero_lt_one
      · exact Complex.continuous_re.comp_continuousOn hQ
      · exact fun s hs ↦ (Complex.pos_iff.mp (hQpos s (Ioc_subset_Icc_self hs))).1.le
      · exact ⟨0,by norm_num,(Complex.pos_iff.mp (hQpos 0 (by norm_num))).1⟩
    · symm
      change Complex.imCLM (∫ s in (0:ℝ)..1, Q (P s))=0
      rw [← Complex.imCLM.intervalIntegral_comp_comm hQI]
      calc
        _ = ∫ _ : ℝ in (0:ℝ)..1, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          exact (Complex.pos_iff.mp (hQpos s (by rwa [uIcc_of_le zero_le_one] at hs))).2.symm
        _ = 0 := intervalIntegral.integral_zero

private def crossoverMatrixSandwich (S : M) : M →L[ℂ] M :=
  ({ toFun := fun A ↦ S*A*S
     map_add' := fun A B ↦ by simp only [Matrix.mul_add,Matrix.add_mul]
     map_smul' := fun c A ↦ by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] } :
    M →ₗ[ℂ] M).toContinuousLinearMap

theorem crossoverMeanNormalizedFrame_properties (P : ℝ → M) (hP : ContinuousOn P J)
    (hPos : ∀ s∈J, (P s).PosDef) :
    ContinuousOn (crossoverMeanNormalizedFrame P) J ∧
      (∀ s∈J, (crossoverMeanNormalizedFrame P s).PosDef) ∧
      crossoverMatrixPathIntegral (crossoverMeanNormalizedFrame P)=1 := by
  let K := crossoverMatrixPathIntegral P
  let S := CFC.sqrt K
  have hK : K.PosDef := crossoverMatrixPathIntegral_posDef P hP hPos
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hSq : S*S=K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hU : IsUnit S := isUnit_of_mul_isUnit_left (hSq.symm ▸ hK.isUnit)
  have hD : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hU
  have hSi : Function.Injective (S⁻¹).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hU)
  let L := crossoverMatrixSandwich S⁻¹
  have hC : ContinuousOn (crossoverMeanNormalizedFrame P) J := L.continuous.comp_continuousOn hP
  refine ⟨hC,fun s hs ↦ ?_,?_⟩
  · change (S⁻¹*P s*S⁻¹).PosDef
    have h := (hPos s hs).conjTranspose_mul_mul_same hSi
    rwa [hS.isHermitian.inv.eq] at h
  · have hPI : IntervalIntegrable P volume 0 1 := hP.intervalIntegrable_of_Icc zero_le_one
    rw [crossoverMatrixPathIntegral_eq_intervalIntegral _ (hC.intervalIntegrable_of_Icc zero_le_one)]
    change (∫ s in (0:ℝ)..1, L (P s))=1
    rw [L.intervalIntegral_comp_comm hPI,← crossoverMatrixPathIntegral_eq_intervalIntegral _ hPI]
    change S⁻¹*K*S⁻¹=1
    rw [← hSq,← Matrix.mul_assoc S⁻¹ S S,Matrix.nonsing_inv_mul _ hD,
      Matrix.one_mul,Matrix.mul_nonsing_inv _ hD]

end NHBandPoisson
