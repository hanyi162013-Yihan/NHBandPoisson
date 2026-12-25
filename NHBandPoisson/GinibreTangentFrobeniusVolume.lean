module

public import NHBandPoisson.GinibreHermitianRealVolume
public import NHBandPoisson.GinibreFrameTangentGaussian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Frobenius-orthonormal shear components contribute an exact factor two per complex entry. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "P" => FlagLowerEntry k
local notation "F" => Fin k
local notation "K" => GinibreHermitianComponent k
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrobeniusCoordinateVolumeFactor (k : ℕ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)^Fintype.card (FlagLowerEntry k)

theorem ginibreFrobeniusCoordinateVolumeFactor_ne_top (k : ℕ) :
    ginibreFrobeniusCoordinateVolumeFactor k≠⊤ := ENNReal.pow_ne_top (by norm_num)

def ginibreFrobeniusShearScale (k : ℕ) : HermitianMatrixCoordinates k →ₗ[ℝ] HermitianMatrixCoordinates k :=
  (LinearMap.id : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)).prodMap
    ((Real.sqrt 2)⁻¹ • (LinearMap.id : (FlagLowerEntry k → ℂ) →ₗ[ℝ] (FlagLowerEntry k → ℂ)))

theorem volume_map_ginibreFrobeniusShearScale (k : ℕ) :
    (volume : Measure (HermitianMatrixCoordinates k)).map (ginibreFrobeniusShearScale k) =
      ginibreFrobeniusCoordinateVolumeFactor k • volume := by
  let G := ginibreFrobeniusShearScale k
  let p := Fintype.card (FlagLowerEntry k)
  have hDim : Module.finrank ℝ (FlagLowerEntry k → ℂ)=2*p := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,p,Nat.mul_comm]
  have hDet : G.det=((2:ℝ)^p)⁻¹ := by
    unfold G ginibreFrobeniusShearScale
    rw [LinearMap.det_prodMap,LinearMap.det_id,LinearMap.det_smul,LinearMap.det_id,one_mul,mul_one,
      hDim,inv_pow,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hNZ : G.det≠0 := hDet.symm ▸ inv_ne_zero (pow_ne_zero _ (by norm_num))
  let μ : Measure (Fin k → ℝ) := volume
  let ν : Measure (FlagLowerEntry k → ℂ) := volume
  let _ : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (Fin k → ℝ)).IsAddHaarMeasure)
  let _ : ν.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (FlagLowerEntry k → ℂ)).IsAddHaarMeasure)
  let _ : (volume : Measure (HermitianMatrixCoordinates k)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure μ ν
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hNZ,hDet,inv_inv,abs_of_pos (by positivity),
    ginibreFrobeniusCoordinateVolumeFactor,ENNReal.ofReal_pow (by norm_num)]
  change (ENNReal.ofReal (2:ℝ))^p • volume=(2:ℝ≥0∞)^p • volume
  rw [show ENNReal.ofReal (2:ℝ)=(2:ℝ≥0∞) by norm_num]

theorem measurable_ginibreHermitianTangentOfComponents :
    Measurable (ginibreHermitianTangentOfComponents (k:=k)) := by
  have h₁ : Measurable (fun x : K → ℝ ↦ fun i : F ↦ x (.inl i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i : K)
  have h₂ : Measurable (fun x : K → ℝ ↦ fun p : P ↦
      (⟨x (.inr (.inl p))/Real.sqrt 2,x (.inr (.inr p))/Real.sqrt 2⟩:ℂ)) := by
    apply measurable_pi_iff.mpr
    intro p
    let f (x : K → ℝ) :=
      (x (.inr (.inl p))/Real.sqrt 2,x (.inr (.inr p))/Real.sqrt 2)
    have hf : Measurable f :=
      ((measurable_pi_apply _).div_const _).prodMk ((measurable_pi_apply _).div_const _)
    exact Complex.measurableEquivRealProd.symm.measurable.comp hf
  exact h₁.prodMk h₂

theorem volume_map_ginibreHermitianTangentOfComponents :
    (volume : Measure (K → ℝ)).map (ginibreHermitianTangentOfComponents (k:=k)) =
      ginibreFrobeniusCoordinateVolumeFactor k • volume := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : F × F ↦ ℝ) (ginibreHermitianRealIndex k)
  let G := ginibreHermitianRealVolumeEquiv k
  let L := ginibreFrobeniusShearScale k
  have hE : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft _ (ginibreHermitianRealIndex k)
  have hG : MeasurePreserving G volume volume := volume_preserving_ginibreHermitianRealVolumeEquiv k
  have hL : Measurable L := L.toContinuousLinearMap.continuous.measurable
  have hEq : ginibreHermitianTangentOfComponents (k:=k) = L ∘ G ∘ E := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,ginibreHermitianRealVolumeEquiv_apply]
    have h (i : K) : E x (ginibreHermitianRealIndex k i)=x i := by
      simp [E,MeasurableEquiv.piCongrLeft_apply_apply]
    apply Prod.ext
    · funext i
      exact (h (.inl i)).symm
    · funext p
      have hp₁ := h (.inr (.inl p))
      have hp₂ := h (.inr (.inr p))
      change E x (p.1,p.2.val)=x (.inr (.inl p)) at hp₁
      change E x (p.2.val,p.1)=x (.inr (.inr p)) at hp₂
      change (⟨x (.inr (.inl p))/Real.sqrt 2,x (.inr (.inr p))/Real.sqrt 2⟩:ℂ) =
        (Real.sqrt 2)⁻¹ • ((E x (p.1,p.2.val):ℂ)+Complex.I*(E x (p.2.val,p.1):ℂ))
      rw [hp₁,hp₂]
      apply Complex.ext
      · simp only [Complex.smul_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
          Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,smul_eq_mul]
        rw [div_eq_mul_inv,mul_comm]
      · simp only [Complex.smul_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
          Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,smul_eq_mul]
        rw [div_eq_mul_inv,mul_comm]
  rw [hEq,← Measure.map_map hL (hG.measurable.comp hE.measurable),
    ← Measure.map_map hG.measurable hE.measurable,hE.map_eq,hG.map_eq,
    volume_map_ginibreFrobeniusShearScale]

end NHBandPoisson
