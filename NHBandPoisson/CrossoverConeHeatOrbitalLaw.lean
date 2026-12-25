module

public import NHBandPoisson.CrossoverConeRadialHeatNormalization
public import NHBandPoisson.CrossoverConeWeylVolume
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Haar conjugation lifts the normalized radial identity law to a
probability on Hermitian matrices. Its exact reference measure is the
Frobenius-normalized cone volume. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "Y[" k "]" => (Fin k → ℝ)
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "ν[" k "]" => Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))

/-- The spectral readout from log eigenvalues and a unitary angle. -/
def crossoverConeOrbitalReadout (k : ℕ) (p : Y[k]×U[k]) : M[k] :=
  ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (p.1 i)) p.2

theorem continuous_crossoverConeOrbitalReadout (k : ℕ) :
    Continuous (crossoverConeOrbitalReadout k) := by
  have h : Continuous (fun x : Y[k] ↦ fun i ↦ Real.exp (x i)) :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)
  exact continuous_ginibreHermitianOrbitalMatrix.comp ((h.comp continuous_fst).prodMk continuous_snd)

theorem posDef_crossoverConeOrbitalReadout (k : ℕ) (p : Y[k]×U[k]) :
    (crossoverConeOrbitalReadout k p).PosDef := by
  unfold crossoverConeOrbitalReadout ginibreHermitianOrbitalMatrix
  rw [Unitary.conjStarAlgAut_apply]
  have hu : IsUnit p.2.val := Unitary.isUnit_coe
  rw [hu.posDef_star_right_conjugate_iff,Matrix.posDef_diagonal_iff]
  intro i
  change 0 < (Real.exp (p.1 i) : ℂ)
  exact Complex.pos_iff.mpr ⟨by simpa only [Complex.ofReal_re] using Real.exp_pos (p.1 i),
    Complex.ofReal_im (Real.exp (p.1 i))⟩

/-- The analytic heat law at the identity, lifted by an independent Haar angle. -/
def crossoverConeIdentityHeatOrbitalLaw (k : ℕ) {T : ℝ} (hT : 0<T) : ProbabilityMeasure M[k] :=
  ((crossoverConeIdentityRadialHeatLaw (k:=k) hT).prod
    (⟨complexUnitaryHaar (Fin k), inferInstance⟩ : ProbabilityMeasure U[k])).map
      (crossoverConeOrbitalReadout k)

theorem ae_crossoverConeIdentityHeatOrbitalLaw_posDef (k : ℕ) {T : ℝ} (hT : 0<T) :
    ∀ᵐ P ∂(crossoverConeIdentityHeatOrbitalLaw k hT : Measure M[k]),P.PosDef := by
  let R := crossoverConeOrbitalReadout k
  change ∀ᵐ P ∂Measure.map R _,P.PosDef
  have hM : MeasurableSet {P : M[k] | P.PosDef} := by
    have hEq : {P : M[k] | P.PosDef} =
        {P : M[k] | P.PosSemidef} ∩ {P : M[k] | P.det≠0} := by
      ext P
      exact ⟨fun h ↦ ⟨h.posSemidef,h.posSemidef.posDef_iff_det_ne_zero.mp h⟩,
        fun h ↦ h.1.posDef_iff_det_ne_zero.mpr h.2⟩
    rw [hEq]
    exact (Matrix.posSemidef_is_closed (n:=Fin k) (𝕜:=ℂ)).measurableSet.inter
      (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl
  exact (ae_map_iff (continuous_crossoverConeOrbitalReadout k).measurable.aemeasurable hM).mpr
    (ae_of_all _ (posDef_crossoverConeOrbitalReadout k))

/-- The reference measure before reading out the Hermitian matrix. -/
def crossoverConeWeylOrbitalMeasure (k : ℕ) : Measure (Y[k]×U[k]) :=
  (ν[k].withDensity (fun y ↦ ENNReal.ofReal (crossoverConeWeylDenominator y^2))).prod
    (complexUnitaryHaar (Fin k))

theorem crossoverConeInvariantVolume_eq_orbitalReadout (k : ℕ) :
    crossoverConeInvariantVolume k =
      ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1)) •
        (crossoverConeWeylOrbitalMeasure (k+1)).map (crossoverConeOrbitalReadout (k+1)) := by
  let r := k+1
  let R := crossoverConeOrbitalReadout r
  let w (y : Y[r]) := ENNReal.ofReal (crossoverConeWeylDenominator y^2)
  let μ := complexUnitaryHaar (Fin r)
  have hR : Measurable R := (continuous_crossoverConeOrbitalReadout r).measurable
  have hD : Continuous (crossoverConeWeylDenominator (k:=r)) := by
    unfold crossoverConeWeylDenominator
    exact (continuous_matrix fun i j ↦ Real.continuous_exp.comp
      ((continuous_apply j).const_mul _)).matrix_det
  have hw : Measurable w := (hD.pow 2).measurable.ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_crossoverConeInvariantVolume_weyl k f hf,lintegral_smul_measure,
    smul_eq_mul,lintegral_map hf hR]
  change _ = ENNReal.ofReal (crossoverConeRadialVolumeScale r)*
    (∫⁻ p, (f ∘ R) p ∂(ν[r].withDensity w).prod μ)
  have hw' : Measurable (fun p : Y[r]×U[r] ↦ w p.1) := hw.comp measurable_fst
  rw [prod_withDensity_left hw,
    lintegral_withDensity_eq_lintegral_mul _ hw' (hf.comp hR)]
  rw [lintegral_prod _ (hw'.mul (hf.comp hR)).aemeasurable]
  congr 1
  apply lintegral_congr
  intro y
  have hMeas : Measurable (fun u ↦ f (R (y,u))) := (hf.comp hR).comp
    (measurable_const.prodMk measurable_id)
  exact (lintegral_const_mul (w y) hMeas).symm

theorem crossoverConeIdentityHeatOrbitalLaw_eq_map_withDensity (k : ℕ) {T : ℝ} (hT : 0<T) :
    (crossoverConeIdentityHeatOrbitalLaw k hT : Measure M[k]) =
      ((crossoverConeWeylOrbitalMeasure k).withDensity
        (fun p ↦ ENNReal.ofReal (crossoverConeContinuousRadialHeatKernel T (0 : Y[k]) p.1))).map
        (crossoverConeOrbitalReadout k) := by
  let w (y : Y[k]) := ENNReal.ofReal ((crossoverConeWeylDenominator y)^2)
  let h (y : Y[k]) := ENNReal.ofReal (crossoverConeContinuousRadialHeatKernel T (0:Y[k]) y)
  let μ := complexUnitaryHaar (Fin k)
  have hD : Continuous (crossoverConeWeylDenominator (k:=k)) := by
    unfold crossoverConeWeylDenominator
    exact (continuous_matrix fun i j ↦ Real.continuous_exp.comp
      ((continuous_apply j).const_mul _)).matrix_det
  have hw : Measurable w := (hD.pow 2).measurable.ennreal_ofReal
  have hh : Measurable h :=
    (((continuous_crossoverConeContinuousRadialHeatKernel T).comp
      ((continuous_const : Continuous (fun _ : Y[k] ↦ (0:Y[k]))).prodMk continuous_id)).measurable).ennreal_ofReal
  have hMul :
      (fun y : Y[k] ↦ ENNReal.ofReal (crossoverConeIdentityRadialHeatDensity T y))=
        (fun y ↦ w y*h y) := by
    funext y
    unfold crossoverConeIdentityRadialHeatDensity
    rw [mul_comm,ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [crossoverConeIdentityHeatOrbitalLaw,ProbabilityMeasure.toMeasure_map]
  change ((ν[k].withDensity (fun y ↦ ENNReal.ofReal (crossoverConeIdentityRadialHeatDensity T y))).prod μ).map
      (crossoverConeOrbitalReadout k) =
    (((ν[k].withDensity w).prod μ).withDensity (h ∘ Prod.fst)).map (crossoverConeOrbitalReadout k)
  have hwh : Measurable (fun y : Y[k] ↦ w y*h y) := hw.mul hh
  have hw' : Measurable (fun p : Y[k]×U[k] ↦ w p.1) := hw.comp measurable_fst
  have hh' : Measurable (h ∘ (Prod.fst : Y[k]×U[k]→Y[k])) := hh.comp measurable_fst
  rw [hMul,prod_withDensity_left hwh,prod_withDensity_left hw,
    ← withDensity_mul _ hw' hh']
  rfl

theorem crossoverConeIdentityHeatOrbitalLaw_absolutelyContinuous (k : ℕ) {T : ℝ} (hT : 0<T) :
    (crossoverConeIdentityHeatOrbitalLaw (k+1) hT : Measure M[k+1]) ≪ crossoverConeInvariantVolume k := by
  rw [crossoverConeIdentityHeatOrbitalLaw_eq_map_withDensity,crossoverConeInvariantVolume_eq_orbitalReadout]
  have hS : ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1))≠0 := by
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    unfold crossoverConeRadialVolumeScale
    exact div_pos (by positivity) (ginibreWeylGaussianMass_pos _)
  exact ((withDensity_absolutelyContinuous _ _).map
    (continuous_crossoverConeOrbitalReadout (k+1)).measurable).smul_right hS

end NHBandPoisson
