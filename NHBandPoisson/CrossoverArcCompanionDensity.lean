module

public import NHBandPoisson.CrossoverArcCompanionSpatial
public import NHBandPoisson.CrossoverArcSpatialBorderSquare
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The unguarded tilted-moment majorant has an explicit microscopic
spectral density given by the spatial Schur determinant moment. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

theorem lintegral_complex_mul_left_scaling (ε : ℂ) (hε : ε≠0) (F : ℂ→ℝ≥0∞) :
    (∫⁻ e : ℂ,F e)=ENNReal.ofReal (‖ε‖^2)*∫⁻ z : ℂ,F (ε*z) := by
  let T : ℂ ≃ᵐ ℂ := {
    toFun := fun z ↦ ε*z
    invFun := fun z ↦ z/ε
    left_inv := fun z ↦ by
      change (ε*z)/ε=z
      rw [mul_comm ε,mul_div_cancel_right₀ _ hε]
    right_inv := fun z ↦ by
      change ε*(z/ε)=z
      rw [mul_comm ε,div_mul_cancel₀ _ hε]
    measurable_toFun := (continuous_const.mul continuous_id).measurable
    measurable_invFun := (continuous_id.div_const _).measurable }
  let L := (ε • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ
  have hD : LinearMap.det L=‖ε‖^2 := by
    unfold L
    rw [LinearMap.det_restrictScalars,LinearMap.det_smul,Module.finrank_self,pow_one,
      LinearMap.det_id,mul_one,Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq _
  have hd : 0<‖ε‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hε)
  have hMap : (volume : Measure ℂ).map T=ENNReal.ofReal (‖ε‖^2)⁻¹ • volume := by
    change volume.map L=_
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hD.symm ▸ hd.ne'),
      hD,abs_inv,abs_of_pos hd]
  change (∫⁻ e : ℂ,F e)=ENNReal.ofReal (‖ε‖^2)*∫⁻ z : ℂ,F (T z)
  rw [← lintegral_map_equiv F T,hMap,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul hd.le,mul_inv_cancel₀ hd.ne',ENNReal.ofReal_one,one_mul]

variable {l k m n : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R

def crossoverRingArcSpatialCompanionDensity
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) (ε z w : ℂ) (b : ℂ→ℂ) : ℝ≥0∞ :=
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let β := crossoverRingArcSpatialSite A a ε z ∘ d
  let B (i : R) := β i+(ε*w)*(if (d i).1∈A then 1 else 0)
  let V (u : U) (i : R) := (if (d i).1∈A then 1 else 0)*u.val i (Sum.inl 0)
  ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ u : U,crossoverArcSchurSpatialPinDensity d q γ β u*
      (ENNReal.ofReal (‖Complex.exp (-w*conj (b z))‖^2)*
        crossoverArcSpatialBorderSquaredMoment d q γ β B u (V u))
    ∂complexUnitaryHaar R

set_option maxHeartbeats 3400000 in
theorem crossoverRingArcSpatialCompanionIntegral_false_eq_density
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) {ε : ℂ} (hε : ε≠0) (w : ℂ) (b : ℂ→ℂ)
    (ψ : ℂ→ℝ≥0∞) (hψ : ∀ z,ψ z≠⊤) :
    crossoverRingArcSpatialCompanionIntegral h hm A a ε w b ψ false=
      ∫⁻ z : ℂ,ψ z*crossoverRingArcSpatialCompanionDensity h hm A a ε z w b := by
  unfold crossoverRingArcSpatialCompanionIntegral crossoverRingArcSpatialCompanionDensity
  simp only [Bool.false_eq_true,false_and,ite_false]
  rw [lintegral_complex_mul_left_scaling ε hε]
  have hScale (z : ℂ) : (ε*z)/ε=z := by rw [mul_comm ε,mul_div_cancel_right₀ _ hε]
  simp only [hScale]
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let C := ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)
  have hC : C≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1))]
  change C*(∫⁻ z : ℂ,_) = _
  rw [← lintegral_const_mul' C _ hC]
  apply lintegral_congr
  intro z
  let β := crossoverRingArcSpatialSite A a ε z ∘ d
  let B (i : R) := β i+(ε*w)*(if (d i).1∈A then 1 else 0)
  let V (u : U) (i : R) := (if (d i).1∈A then 1 else 0)*u.val i (Sum.inl 0)
  let P (u : U) := crossoverArcSchurSpatialPinDensity d q γ β u
  let ν := schurFlagRegressionSampleLaw S q γ
  let H (u : U) (x : SchurFlagSplitRows S q) := crossoverRankOneSpatialBorder d q β B u (V u) x
  let G := Complex.exp (-w*conj (b z))
  let g₀ := ENNReal.ofReal (‖G‖^2)
  let M (u : U) := crossoverArcSpatialBorderSquaredMoment d q γ β B u (V u)
  change C*(∫⁻ u : U,P u*(∫⁻ x,ψ z*ENNReal.ofReal (‖G*H u x‖^2) ∂ν) ∂complexUnitaryHaar R)=
    ψ z*(C*(∫⁻ u : U,P u*(g₀*M u) ∂complexUnitaryHaar R))
  rw [mul_left_comm (ψ z),← lintegral_const_mul' _ _ (hψ z)]
  refine congrArg (fun t : ℝ≥0∞ ↦ C*t) (lintegral_congr fun u ↦ ?_)
  have hM : Measurable (fun x ↦ ENNReal.ofReal (‖H u x‖^2)) :=
    ((measurable_crossoverRankOneSpatialBorder_fixedFrame d q β B u (V u)).norm.pow_const (2:ℕ)).ennreal_ofReal
  have hInt : (∫⁻ x,ψ z*ENNReal.ofReal (‖G*H u x‖^2) ∂ν)=ψ z*(g₀*M u) := by
    simp only [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg ‖G‖),← mul_assoc (ψ z)]
    rw [lintegral_const_mul _ hM,lintegral_crossoverRankOneSpatialBorder_norm_sq]
  rw [hInt]
  ac_rfl

theorem lintegral_crossoverRingArcGaugedCompanion_le_density
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) {ε : ℂ} (hε : ε≠0) (w : ℂ)
    (b : ℂ→ℂ) (hb : Measurable b) (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) (hTop : ∀ z,ψ z≠⊤) :
    (∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      crossoverRingArcGaugedCompanionMark A a ε w b ψ (X,z)) ∂matrixLaw (1+k) (l+1))≤
      ∫⁻ z : ℂ,ψ z*crossoverRingArcSpatialCompanionDensity h hm A a ε z w b := by
  rw [lintegral_crossoverRingArcGaugedCompanion_eq_spatialSchur h hm A a hε w b hb ψ hψ,
    ← crossoverRingArcSpatialCompanionIntegral_false_eq_density h hm A a hε w b ψ hTop]
  exact crossoverRingArcSpatialCompanionIntegral_true_le_false h hm A a ε w b ψ

end NHBandPoisson
