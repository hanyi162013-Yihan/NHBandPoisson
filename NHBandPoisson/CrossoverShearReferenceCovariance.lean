module

public import NHBandPoisson.CrossoverShearReturnDensity
public import NHBandPoisson.GinibreCyclicRowAdditiveScale

/-! The additive terminal covariance has an exact scalar scale, so
the numerator of the shear return-density factor has a fixed limit. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology ComplexOrder Kronecker

namespace NHBandPoisson

local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverCyclicShearReferenceCovariance (k l : ℕ) (q W : ℝ) : R[k] :=
  (3*((l+1:ℝ)/W/2)/(2*(1-q))) • 1

theorem crossoverShearRowFreePathLaw_additive_endpoint
    (k l : ℕ) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : q≤1-δ) (hW : 0<W) :
    crossoverMatrixRowEndpointCrossMoment (crossoverShearRowFreePathLaw
      (ginibreCyclicComplexRowCovariance l q W) (fun _ ↦ (1:M[k]))) 1 =
      crossoverCyclicShearReferenceCovariance k l q W := by
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
  rw [crossoverShearRowFreePathLaw_endpointCrossMoment hK.posSemidef]
  rw [ginibreRowConstraintCovariance_additive,
    sum_entries_ginibreCyclicComplexRowCovariance hq hδ hδ' hBulk hW]
  unfold gaussianProperComplexRealCovariance crossoverCyclicShearReferenceCovariance
  rw [gaussianComplexMatrixRealification_real_smul,gaussianComplexMatrixRealification_one,smul_smul]
  have hQ : 0<1-q := by linarith only [hδ,hBulk]
  congr 1
  field_simp

theorem tendsto_crossoverCyclicShearReferenceCovariance (k : ℕ)
    (l : ℕ→ℕ) (q W : ℕ→ℝ) {q₀ τ : ℝ} (hq₀ : q₀<1)
    (hQ : Tendsto q atTop (𝓝 q₀))
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)) atTop
      (𝓝 ((3*(τ/2)/(2*(1-q₀))) • (1:R[k]))) := by
  have hD : 2*(1-q₀)≠0 := (mul_pos (by norm_num) (sub_pos.mpr hq₀)).ne'
  have hh := (tendsto_const_nhds (x:=(3:ℝ))).mul
    (hRatio.div_const 2)
  have hv : Tendsto (fun n ↦ 2*(1-q n)) atTop (𝓝 (2*(1-q₀))) :=
    (tendsto_const_nhds (x:=(2:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hQ)
  exact (hh.div hv hD).smul tendsto_const_nhds

end NHBandPoisson
