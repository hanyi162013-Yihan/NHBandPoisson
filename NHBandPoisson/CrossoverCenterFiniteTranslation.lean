module

public import NHBandPoisson.CrossoverSpatialMarkedDensityInvariance

/-! Constant spatial sources translate the finite divided response. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "R[" k "," m "]" => Fin k ⊕ Fin m

theorem schurFlagUpperOfSpectral_add_const {k : ℕ} (z : Fin k→ℂ) (a : ℂ)
    (v : FlagLowerEntry k→ℂ) :
    schurFlagUpperOfSpectral (fun i ↦ z i+a) v =
      schurFlagUpperOfSpectral z v+a • (1:Matrix (Fin k) (Fin k) ℂ) := by
  unfold schurFlagUpperOfSpectral
  suffices h : diagonal (fun i ↦ z i+a)=diagonal z+a • (1:Matrix (Fin k) (Fin k) ℂ) by
    rw [h,add_right_comm]
  ext i j
  by_cases h : i=j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

theorem schurFlagUnitaryComplementDetWeight_add_const {k m : ℕ}
    (u : ComplexUnitary R[k,m]) (z : Fin k→ℂ) (a : ℂ) (X : Matrix R[k,m] R[k,m] ℂ) :
    schurFlagUnitaryComplementDetWeight u (fun i ↦ z i+a) (X+a • 1) =
      schurFlagUnitaryComplementDetWeight u z X := by
  have h : u.valᴴ*(X+a • 1)*u.val = u.valᴴ*X*u.val+a • 1 := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      complexUnitary_conjTranspose_mul]
  unfold schurFlagUnitaryComplementDetWeight
  rw [h]
  dsimp only
  apply congrArg ENNReal.ofReal
  apply Finset.prod_congr rfl
  intro i _
  have hblock : (u.valᴴ*X*u.val+a • 1).toBlocks₂₂ =
      (u.valᴴ*X*u.val).toBlocks₂₂+a • (1:Matrix (Fin m) (Fin m) ℂ) := by
    ext j t
    simp [Matrix.toBlocks₂₂,Matrix.one_apply]
  rw [hblock,add_smul]
  have hs : (u.valᴴ*X*u.val).toBlocks₂₂ + a • (1 : Matrix (Fin m) (Fin m) ℂ) -
        (z i • 1+a • 1) = (u.valᴴ*X*u.val).toBlocks₂₂ - z i • 1 := by abel
  rw [hs]

theorem crossoverSpatialFiniteHaarResponse_add_const {k m W L : ℕ}
    (d : R[k,m]≃Site W L) (q : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (σ : ℝ≥0) (a : ℂ) (u : ComplexUnitary R[k,m]) (z : Fin k→ℂ) (v : FlagLowerEntry k→ℂ) :
    crossoverSpatialFiniteHaarResponse d q σ (fun _ ↦ a) u (fun i ↦ z i+a) v =
      crossoverSpatialFiniteHaarResponse d q σ 0 u z v := by
  have hA : schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral (fun i ↦ z i+a) v)
      (fun _ : Fin L ↦ a) =
      schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) (0 : Fin L→ℂ) := by
    funext i
    rw [schurFlagRingShiftedSpectralMatrices,schurFlagRingShiftedSpectralMatrices,
      schurFlagUpperOfSpectral_add_const,add_sub_cancel_right,Pi.zero_apply,zero_smul,sub_zero]
  have hShift : Matrix.diagonal (fun _ : R[k,m] ↦ a)=a • (1:Matrix R[k,m] R[k,m] ℂ) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  unfold crossoverSpatialFiniteHaarResponse
  dsimp only
  rw [hA,hShift]
  simp only [schurFlagUnitaryComplementDetWeight_add_const,Pi.zero_apply,Matrix.diagonal_zero,add_zero]

theorem crossoverSpatialFiniteDividedHaarTest_constSource_translate
    (k l m p : ℕ) (d : R[k+1,m]≃Site ((k+1)+p) (l+1))
    (z : Fin (k+1)→ℂ) (a : ℂ)
    (f : ((Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)×(FlagLowerEntry (k+1)→ℂ))→ℝ≥0∞) :
    crossoverSpatialFiniteDividedHaarTest k l m p d (fun i ↦ z i+a) (fun _ ↦ a) f =
      crossoverSpatialFiniteDividedHaarTest k l m p d z 0 f := by
  unfold crossoverSpatialFiniteDividedHaarTest
  simp only [mul_add,Pi.zero_apply,mul_zero,crossoverSpatialFiniteHaarResponse_add_const]
  rfl

end NHBandPoisson
