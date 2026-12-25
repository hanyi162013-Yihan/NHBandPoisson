module

public import NHBandPoisson.CrossoverFreeCholeskyShearTangent

/-! The normalized new log diagonal and normalized shear paths
have a product tangent law at time zero. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => (X[k]×P)

def crossoverCholeskyNormalizedDiagonalFamily (v t : ℝ) : ProbabilityMeasure P :=
  (crossoverBrownianFreeDriverLaw 1).map
    (fun f : P ↦ (1/2:ℝ) • f+(Real.sqrt t*v) • unitIntervalTime)

theorem continuous_crossoverCholeskyNormalizedDiagonalFamily (v : ℝ) :
    Continuous (crossoverCholeskyNormalizedDiagonalFamily v) := by
  let F (p : ℝ×P) := (1/2:ℝ) • p.2+(Real.sqrt p.1*v) • unitIntervalTime
  have hF : Continuous F :=
    ((continuous_snd : Continuous (Prod.snd : ℝ×P→P)).const_smul (1/2:ℝ)).add
      (((Real.continuous_sqrt.comp continuous_fst).mul_const v).smul continuous_const)
  exact (continuous_probabilityMeasure_map_family hF).comp (continuous_id.prodMk continuous_const)

theorem crossoverCholeskyNormalizedDiagonalFamily_zero (v : ℝ) :
    crossoverCholeskyNormalizedDiagonalFamily v 0=crossoverCholeskyDiagonalFreePathLaw 1 0 := by
  unfold crossoverCholeskyNormalizedDiagonalFamily crossoverCholeskyDiagonalFreePathLaw
  simp only [Real.sqrt_zero,zero_mul,mul_zero]

theorem crossoverCholeskyNormalizedDiagonalFamily_rescaled {t : ℝ} (ht : 0<t) (v : ℝ) :
    (crossoverCholeskyNormalizedDiagonalFamily v t).map (fun b : P ↦ Real.sqrt t • b)=
      crossoverCholeskyDiagonalFreePathLaw t v := by
  rw [← crossoverCholeskyDiagonalTimeFamily_eq ht.le]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverCholeskyNormalizedDiagonalFamily,crossoverCholeskyDiagonalTimeFamily,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext b
  change Real.sqrt t • ((1/2:ℝ) • b+(Real.sqrt t*v) • unitIntervalTime)=
    (Real.sqrt t/2) • b+(t*v) • unitIntervalTime
  rw [smul_add,smul_smul,smul_smul,← mul_assoc,Real.mul_self_sqrt ht.le]
  ring_nf

def crossoverCholeskyJointTangentRowFamily (k : ℕ) (p : ℝ×Z[k]) : ProbabilityMeasure (P×V[k]) :=
  (crossoverFreeCholeskyShearFiber k zero_lt_one (p.2.1,Real.sqrt p.1 • p.2.2)).map
    (fun z ↦ (p.2.2,z))

theorem continuous_crossoverCholeskyJointTangentRowFamily (k : ℕ) :
    Continuous (crossoverCholeskyJointTangentRowFamily k) := by
  let F (p : (ℝ×Z[k])×V[k]) := (p.1.2.2,p.2)
  have hF : Continuous F := continuous_fst.snd.snd.prodMk continuous_snd
  have hS : Continuous (fun p : ℝ×Z[k] ↦ (p.2.1,Real.sqrt p.1 • p.2.2)) :=
    continuous_snd.fst.prodMk ((Real.continuous_sqrt.comp continuous_fst).smul continuous_snd.snd)
  exact (continuous_probabilityMeasure_map_family hF).comp
    (continuous_id.prodMk ((continuous_crossoverFreeCholeskyShearFiber k zero_lt_one).comp hS))

def crossoverFreeCholeskyJointTangentRowLaw (v : ℕ→ℝ) (k : ℕ) (t : ℝ) : ProbabilityMeasure (P×V[k+1]) :=
  probabilityMeasureComposeKernel
    (probabilityMeasureKernelOfContinuous _ (continuous_crossoverCholeskyJointTangentRowFamily (k+1)))
    ((diracProba t).prod ((crossoverFreeCholeskyTimeFamily v k t).prod
      (crossoverCholeskyNormalizedDiagonalFamily (v (k+1)) t)))

theorem continuous_crossoverFreeCholeskyJointTangentRowLaw (v : ℕ→ℝ) (k : ℕ) :
    Continuous (crossoverFreeCholeskyJointTangentRowLaw v k) := by
  have hProd := ProbabilityMeasure.continuous_prod.comp
    ((continuous_crossoverFreeCholeskyTimeFamily v k).prodMk
      (continuous_crossoverCholeskyNormalizedDiagonalFamily (v (k+1))))
  exact (continuous_probabilityMeasureComposeKernel_of_continuous _
    (continuous_crossoverCholeskyJointTangentRowFamily (k+1))).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk hProd))

theorem crossoverFreeCholeskyJointTangentRowLaw_zero (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyJointTangentRowLaw v k 0=
      (crossoverCholeskyDiagonalFreePathLaw 1 0).prod
        (crossoverFreeCholeskyShearFiber (k+1) zero_lt_one (crossoverCholeskyIdentityPath (k+1),0)) := by
  let j := k+1
  let x := crossoverCholeskyIdentityPath j
  let ρ := (crossoverCholeskyDiagonalFreePathLaw 1 0:Measure P)
  let σ := (crossoverFreeCholeskyShearFiber j zero_lt_one (x,0):Measure V[j])
  let K := probabilityMeasureKernelOfContinuous _ (continuous_crossoverCholeskyJointTangentRowFamily j)
  let G (b : P) : ℝ×Z[j] := (0,(x,b))
  have hG : Measurable G := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hK : (K ∘ G)=(fun b ↦ (Measure.dirac b).prod σ) := by
    funext b
    have hb : Measurable (Prod.mk b : V[j]→P×V[j]) := measurable_const.prodMk measurable_id
    change ((crossoverCholeskyJointTangentRowFamily j (0,(x,b))):Measure (P×V[j]))=_
    unfold crossoverCholeskyJointTangentRowFamily
    rw [ProbabilityMeasure.toMeasure_map,Measure.dirac_prod]
    have h : Real.sqrt (0:ℝ) • b=0 := by rw [Real.sqrt_zero]; exact zero_smul ℝ b
    rw [h]
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverFreeCholeskyJointTangentRowLaw
  rw [crossoverFreeCholeskyTimeFamily_zero,crossoverCholeskyNormalizedDiagonalFamily_zero]
  change ((diracProba (0:ℝ)).prod ((diracProba x).prod (crossoverCholeskyDiagonalFreePathLaw 1 0)):Measure (ℝ×Z[j])).bind K=_
  rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod]
  change ((Measure.dirac (0:ℝ)).prod ((Measure.dirac x).prod ρ)).bind K=_
  have h₁ : Measurable (Prod.mk x : P→Z[j]) := measurable_const.prodMk measurable_id
  have h₂ : Measurable (Prod.mk (0:ℝ) : Z[j]→ℝ×Z[j]) := measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod,Measure.dirac_prod,Measure.map_map h₂ h₁]
  change (ρ.map G).bind K=(ρ.prod σ)
  rw [Measure.bind_map hG.aemeasurable K.measurable.aemeasurable]
  change ρ.bind (K ∘ G)=_
  rw [hK]
  ext s hs
  rw [Measure.bind_apply hs,Measure.prod_apply hs]
  · apply lintegral_congr
    intro b
    rw [Measure.dirac_prod]
    have hb : Measurable (Prod.mk b : V[j]→P×V[j]) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hb hs]
  · rw [← hK]
    exact (K.measurable.comp hG).aemeasurable

end NHBandPoisson
