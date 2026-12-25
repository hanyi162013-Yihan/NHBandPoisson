module

public import NHBandPoisson.CrossoverCyclicComplexShearFreezing
public import NHBandPoisson.CrossoverFreeGaussianRingPathLimit
public import NHBandPoisson.GaussianProductCovariance

/-! The free proper complex row has independent real driver paths at
half the scalar covariance. The whole driver converges jointly. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Kronecker Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => (Fin k×Fin 2)
local notation "E[" k "," n "]" => EuclideanSpace ℝ (J[n]×U[k])
local notation "P" => C(unitInterval,ℝ)

theorem ginibreCyclicComplexRowCovariance_eq_map_real (n : ℕ)
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) :
    ginibreCyclicComplexRowCovariance n q W=
      Complex.ofRealHom.mapMatrix (W⁻¹ • (flatScorePrecision q (n+1))⁻¹) := by
  let A := flatScorePrecision q (n+1)
  let f := Complex.ofRealHom
  have hδ' : δ≤1 := by linarith only [hq,hBulk]
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_flatScorePrecision hq hδ hδ' hBulk _).isUnit
  have hInv : (f.mapMatrix A)⁻¹=f.mapMatrix A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [← map_mul,Matrix.nonsing_inv_mul A hA,map_one]
  unfold ginibreCyclicComplexRowCovariance ginibreCyclicComplexRowPrecision
  change ((W⁻¹:ℝ):ℂ) • (f.mapMatrix A)⁻¹=f.mapMatrix (W⁻¹ • A⁻¹)
  rw [hInv]
  ext i j
  exact (Complex.ofReal_mul _ _).symm

set_option maxHeartbeats 5000000 in
theorem crossoverCyclicProperComplexDriverCovariance_apply (k n : ℕ)
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ)
    (i j : J[n]×U[k]) :
    crossoverCyclicProperComplexDriverCovariance k n q W i j=
      if i.2=j.2 then ((2*W)⁻¹ • (flatScorePrecision q (n+1))⁻¹) i.1 j.1 else 0 := by
  rcases i with ⟨i,a,e⟩
  rcases j with ⟨j,b,f⟩
  unfold crossoverCyclicProperComplexDriverCovariance
  dsimp only
  rw [ginibreCyclicComplexRowCovariance_eq_map_real n hq hδ hBulk]
  let A := (flatScorePrecision q (n+1))⁻¹
  have hK : ∀ i j, (Complex.ofRealHom.mapMatrix (W⁻¹ • A)) i j = (W⁻¹*A i j:ℝ) :=
    fun _ _ ↦ rfl
  simp only [Matrix.submatrix_apply,Equiv.prodAssoc_symm_apply,gaussianProperComplexRealCovariance,
    Matrix.smul_apply,smul_eq_mul,gaussianComplexMatrixRealification,Matrix.kroneckerMap_apply,
    Prod.mk.injEq]
  by_cases hab : a=b
  · subst b
    fin_cases e <;> fin_cases f <;>
      simp [hK,A,← mul_assoc,mul_comm ((2:ℝ)⁻¹) (W⁻¹)]
  · simp [Matrix.one_apply_ne hab,hab]

def crossoverCyclicComplexDriverPaths {k n : ℕ} (x : E[k,n]) : U[k]→P :=
  fun j ↦ quadraticOpenInterpolatedPath n 1 (euclideanCoordinateReadout (fun i ↦ (i,j)) x)

theorem continuous_crossoverCyclicComplexDriverPaths (k n : ℕ) :
    Continuous (crossoverCyclicComplexDriverPaths (k:=k) (n:=n)) :=
  continuous_pi fun j ↦ (quadraticOpenInterpolatedPath n 1).continuous.comp
    (euclideanCoordinateReadout (fun i ↦ (i,j))).continuous

def crossoverCyclicComplexDriverPathLaw (k n : ℕ) (q W : ℝ) : ProbabilityMeasure (U[k]→P) :=
  observationLaw (multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k n q W))
    (continuous_crossoverCyclicComplexDriverPaths k n).measurable

set_option maxHeartbeats 9700000 in
theorem crossoverCyclicComplexDriverPathLaw_eq_pi (k n : ℕ)
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W) :
    crossoverCyclicComplexDriverPathLaw k n q W=
      ProbabilityMeasure.pi (fun _ : U[k] ↦ crossoverFreeGaussianRingPathLaw q (2*W) n) := by
  let S := crossoverCyclicProperComplexDriverCovariance k n q W
  let e := Equiv.prodComm U[k] J[n]
  let R := euclideanCoordinateReadout e
  let K : Matrix J[n] J[n] ℝ := (2*W)⁻¹ • (flatScorePrecision q (n+1))⁻¹
  have hδ' : δ≤1 := by linarith only [hq,hBulk]
  have hK : K.PosSemidef := (posDef_flatScorePrecision hq hδ hδ' hBulk _).inv.posSemidef.smul (by positivity)
  let D : U[k]→GaussianCovarianceCone J[n] := fun _ ↦ ⟨K,hK⟩
  have hS := (crossoverCyclicProperComplexDriver_covariance_bounds k n hq hδ hBulk hW).1
  have hBlock : S.submatrix e e=(rankBlockCovariance D).val := by
    ext i j
    exact crossoverCyclicProperComplexDriverCovariance_apply k n hq hδ hBulk (e i) (e j)
  let ρ := multivariateGaussian (0:E[k,n]) S
  let ν := multivariateGaussian (0:EuclideanSpace ℝ J[n]) K
  have hR := (measurePreserving_euclideanCoordinateReadout_multivariateGaussian e 0 hS).map_eq
  rw [map_zero,hBlock] at hR
  let T := splitGaussianRanks (G:=U[k]) (I:=J[n])
  let A := quadraticOpenInterpolatedPath n 1
  let H (x : U[k]→EuclideanSpace ℝ J[n]) (j : U[k]) := A (x j)
  have hA : Measurable A := A.continuous.measurable
  have hH : Measurable H := measurable_pi_iff.mpr fun j ↦ hA.comp (measurable_pi_apply j)
  have hT : Measurable T := continuous_splitGaussianRanks.measurable
  have hEq : crossoverCyclicComplexDriverPaths (k:=k) (n:=n)=H ∘ T ∘ R := by
    funext x j
    congr 1
  apply ProbabilityMeasure.toMeasure_injective
  change ρ.map (crossoverCyclicComplexDriverPaths (k:=k) (n:=n))=
    Measure.pi (fun _ : U[k] ↦ ν.map A)
  rw [hEq,← Measure.map_map hH (hT.comp R.continuous.measurable),
    ← Measure.map_map hT R.continuous.measurable,hR,(measurePreserving_splitGaussianRanks D).map_eq]
  have : IsProbabilityMeasure (ν.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (hμ:=fun _ ↦ inferInstanceAs (SigmaFinite (ν.map A))) (fun _ ↦ hA.aemeasurable)

theorem tendsto_crossoverCyclicComplexDriverPathLaw (k : ℕ)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := ((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
      openBulkPathFromEndpoint
    Tendsto (fun n ↦ crossoverCyclicComplexDriverPathLaw k (l n) (q n) (W n)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : U[k] ↦ Q))) := by
  intro t Q
  have hR : Tendsto (fun n ↦ (l n+1:ℝ)/(2*W n)) atTop (𝓝 (τ/2)) :=
    (hRatio.div_const 2).congr (fun n ↦ by rw [div_div,mul_comm (W n)])
  have h := tendsto_crossoverFreeGaussianRingPathLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL
    (fun n ↦ 2*W n) (fun n ↦ by positivity [hW n]) (by positivity : 0≤τ/2) hR
  have hProd : Tendsto (fun n ↦ ProbabilityMeasure.pi
      (fun _ : U[k] ↦ crossoverFreeGaussianRingPathLaw (q n) (2*W n) (l n))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : U[k] ↦ Q))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun _ ↦ h)
  exact hProd.congr fun n ↦ (crossoverCyclicComplexDriverPathLaw_eq_pi k (l n) (hq n) hδ (hBulk n) (hW n)).symm

end NHBandPoisson
