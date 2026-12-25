module

public import NHBandPoisson.CrossoverBrownianDriverCovariance
public import NHBandPoisson.CrossoverCholeskyCoordinateFlows
public import NHBandPoisson.CrossoverCholeskyWeylDrift

/-! The Cholesky diagonal driver at each rank is a scaled Brownian
motion plus its Weyl drift. Its centered bridge is independent of
the Gaussian endpoint in the product construction. -/

@[expose] public noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverCholeskyDiagonalWeylDrift (k : ℕ) (i : Fin k) : ℝ :=
  (ginibreWeylFrequencyCenter k-i.val)/2

theorem crossoverCholeskyDiagonalWeylDrift_castSucc {k : ℕ} (i : Fin k) :
    crossoverCholeskyDiagonalWeylDrift (k+1) i.castSucc=crossoverCholeskyDiagonalWeylDrift k i+1/4 := by
  simp only [crossoverCholeskyDiagonalWeylDrift,ginibreWeylFrequencyCenter,Fin.val_castSucc,Nat.cast_succ]
  ring

theorem crossoverCholeskyDiagonalWeylDrift_last (k : ℕ) :
    crossoverCholeskyDiagonalWeylDrift (k+1) (Fin.last k)=-(k:ℝ)/4 := by
  simp only [crossoverCholeskyDiagonalWeylDrift,ginibreWeylFrequencyCenter,Fin.val_last,Nat.cast_succ]
  ring

theorem crossoverCholeskyDiagonalWeylDrift_eq_coordinateDrift (k : ℕ) (i : Fin k) :
    crossoverCholeskyDiagonalWeylDrift k i=((k:ℝ)-1-2*(i.val:ℝ))/4 := by
  unfold crossoverCholeskyDiagonalWeylDrift ginibreWeylFrequencyCenter
  ring

def crossoverCholeskyDiagonalFreePathLaw (T v : ℝ) : ProbabilityMeasure P :=
  (crossoverBrownianFreeDriverLaw T).map (fun f : P ↦ (1/2:ℝ) • f+(T*v) • unitIntervalTime)

def crossoverCholeskyDiagonalBridgeLaw (T : ℝ) : ProbabilityMeasure P :=
  (crossoverBrownianBridgePathLaw T).map (fun f : P ↦ (1/2:ℝ) • f)

def crossoverCholeskyDiagonalEndpointLaw (T v : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal (T*v) (T/4).toNNReal,inferInstance⟩

set_option maxHeartbeats 7700000 in
theorem crossoverCholeskyDiagonalFreePathLaw_eq_bridge_plus_endpoint {T : ℝ} (hT : 0≤T) (v : ℝ) :
    crossoverCholeskyDiagonalFreePathLaw T v =
      ((crossoverCholeskyDiagonalBridgeLaw T).prod (crossoverCholeskyDiagonalEndpointLaw T v)).map
        openBulkPathFromEndpoint := by
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let ν := gaussianReal 0 T.toNNReal
  let S (f : P) := (1/2:ℝ) • f
  let a (x : ℝ) := (1/2:ℝ)*x
  let b (x : ℝ) := x+T*v
  let E := b ∘ a
  let F (f : P) := S f+(T*v) • unitIntervalTime
  let G := openBulkPathFromEndpoint
  have hS : Measurable S :=
    ((continuous_id : Continuous (id:P→P)).const_smul (1/2:ℝ)).measurable
  have ha : Measurable a := measurable_id.const_mul _
  have hb : Measurable b := measurable_id.add_const _
  have hE : Measurable E := hb.comp ha
  have hF : Measurable F := hS.add measurable_const
  have hG : Measurable G := continuous_openBulkPathFromEndpoint.measurable
  have hEMap : ν.map E=gaussianReal (T*v) (T/4).toNNReal := by
    unfold E
    rw [← Measure.map_map hb ha]
    change ((gaussianReal 0 T.toNNReal).map (fun x ↦ (1/2:ℝ)*x)).map (fun x ↦ x+T*v)=_
    rw [gaussianReal_map_const_mul,gaussianReal_map_add_const,mul_zero,zero_add]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal _ hT,Real.coe_toNNReal _ (by positivity : 0≤T/4)]
    ring
  have hRead : F ∘ G=G ∘ Prod.map S E := by
    funext p
    change (1/2:ℝ) • (p.1+p.2 • unitIntervalTime)+(T*v) • unitIntervalTime =
      (1/2:ℝ) • p.1+((1/2:ℝ)*p.2+T*v) • unitIntervalTime
    rw [smul_add,smul_smul,add_smul,add_assoc]
  have hEndpoint : (crossoverCholeskyDiagonalEndpointLaw T v:Measure ℝ)=ν.map E := hEMap.symm
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverCholeskyDiagonalFreePathLaw,crossoverBrownianFreeDriverLaw,
    crossoverCholeskyDiagonalBridgeLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change ((μ.prod ν).map G).map F=((μ.map S).prod (crossoverCholeskyDiagonalEndpointLaw T v:Measure ℝ)).map G
  rw [hEndpoint,Measure.map_prod_map μ ν hS hE,Measure.map_map hF hG,Measure.map_map hG (hS.prodMap hE),hRead]

theorem crossoverCholeskyDiagonalWeylDriver_returnDensity_ratio {T : ℝ} (hT : 0<T) (k : ℕ) :
    ((∏ i : Fin k,gaussianPDFReal (T*crossoverCholeskyDiagonalWeylDrift k i) (T/4).toNNReal 0)/
      ∏ _ : Fin k,gaussianPDFReal 0 (T/4).toNNReal 0) =
      Real.exp (-T*ginibreWeylZeroEnergy k/2) := by
  rw [← crossoverCholeskyDiagonalGaussian_returnDensity_ratio hT k]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold crossoverCholeskyDiagonalWeylDrift gaussianPDFReal
  congr 2
  ring

end NHBandPoisson
