module

public import NHBandPoisson.CrossoverCholeskyDiagonalEndpointDensityKernel
public import NHBandPoisson.CrossoverCholeskyEndpointDensityKernel

/-! The combined row kernel fixes the next diagonal and shear
endpoints. Its value at zero has both Gaussian return factors
and the same weighted row used in the cyclic limit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "Z[" k "]" => (X[k]×P)

def crossoverCholeskyJointEndpointRowKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) (v : ℝ) :
    Kernel ((X[k]×ℝ)×E[k]) X[k+1] :=
  crossoverCholeskyRowEndpointDensityKernel k hk hT ∘ₖ
    ((Kernel.deterministic (Prod.fst : X[k]×ℝ→X[k]) measurable_fst ×ₖ
      (crossoverCholeskyDiagonalEndpointDensityKernel T v).comap Prod.snd measurable_snd) ∥ₖ Kernel.id)

instance crossoverCholeskyJointEndpointRowKernel_isSFiniteKernel (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) (v : ℝ) :
    IsSFiniteKernel (crossoverCholeskyJointEndpointRowKernel k hk hT v) := by
  unfold crossoverCholeskyJointEndpointRowKernel
  infer_instance

theorem crossoverCholeskyJointEndpointRowKernel_apply (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) (v : ℝ) (x : X[k]) (y : ℝ) (z : E[k]) :
    crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,y),z)=
      (crossoverCholeskyDiagonalEndpointDensityKernel T v y).bind
        (fun b ↦ crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),z)) := by
  let F : P→Z[k] := Prod.mk x
  let J (a : Z[k]) := (a,z)
  let K := crossoverCholeskyRowEndpointDensityKernel k hk hT
  let B := crossoverCholeskyDiagonalEndpointDensityKernel T v y
  have hF : Measurable F := measurable_const.prodMk measurable_id
  have hJ : Measurable J := measurable_id.prodMk measurable_const
  unfold crossoverCholeskyJointEndpointRowKernel
  rw [Kernel.comp_apply,Kernel.parallelComp_apply,Kernel.prod_apply,Kernel.deterministic_apply,
    Kernel.comap_apply,Kernel.id_apply,Measure.dirac_prod,Measure.prod_dirac]
  change ((B.map F).map J).bind K=_
  rw [Measure.map_map hJ hF,Measure.bind_map (hJ.comp hF).aemeasurable K.measurable.aemeasurable]
  rfl

theorem crossoverCholeskyJointEndpointRowKernel_zero (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) (v : ℝ) (x : X[k]) :
    crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,0),0)=
      (gaussianPDF (T*v) (T/4).toNNReal 0 *
        ENNReal.ofReal (crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0)) •
      ((crossoverCholeskyDiagonalBridgeLaw T:Measure P).bind
        (fun b ↦ crossoverWeightedCholeskyRowKernel k hk hT (x,b))) := by
  let B := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let K (b : P) := crossoverWeightedCholeskyRowKernel k hk hT (x,b)
  let G (b : P) := crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),(0:E[k]))
  let d := gaussianPDF (T*v) (T/4).toNNReal 0
  let c := ENNReal.ofReal (crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0)
  have hJ : Measurable (Prod.mk x : P→Z[k]) := measurable_const.prodMk measurable_id
  have hK : Measurable K := (crossoverWeightedCholeskyRowKernel k hk hT).measurable.comp hJ
  have hG : Measurable G := (crossoverCholeskyRowEndpointDensityKernel k hk hT).measurable.comp
    (hJ.prodMk measurable_const)
  rw [crossoverCholeskyJointEndpointRowKernel_apply,crossoverCholeskyDiagonalEndpointDensityKernel_zero]
  change (d • B).bind G=(d*c) • B.bind K
  rw [Measure.bind_smul d B hG.aemeasurable,← smul_smul]
  congr 1
  ext s hs
  have hsK : Measurable (fun b : P ↦ K b s) :=
    ((crossoverWeightedCholeskyRowKernel k hk hT).measurable_coe hs).comp hJ
  rw [Measure.bind_apply hs hG.aemeasurable,Measure.smul_apply,Measure.bind_apply hs hK.aemeasurable,smul_eq_mul,
    ← lintegral_const_mul c hsK]
  apply lintegral_congr
  intro b
  rw [show G b=c • K b from crossoverCholeskyRowEndpointDensityKernel_zero k hk hT (x,b),
    Measure.smul_apply,smul_eq_mul]

theorem crossoverCholeskyJointEndpointRowKernel_integrates (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) (v : ℝ) (x : X[k]) :
    ((volume:Measure ℝ).prod (volume:Measure E[k])).bind
      (fun p ↦ crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,p.1),p.2))=
      (crossoverCholeskyDiagonalFreePathLaw T v:Measure P).bind
        (fun b ↦ crossoverFreeCholeskyRowKernel k hT (x,b)) := by
  let J (p : ℝ×E[k]) := ((x,p.1),p.2)
  let K := crossoverCholeskyJointEndpointRowKernel k hk hT v
  let G := crossoverCholeskyRowEndpointDensityKernel k hk hT
  let D := crossoverCholeskyDiagonalEndpointDensityKernel T v
  let F := crossoverFreeCholeskyRowKernel k hT
  let A : Measure ℝ := volume
  let B : Measure E[k] := volume
  have hJ : Measurable J := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hF : Measurable (fun b ↦ F (x,b)) := F.measurable.comp (measurable_const.prodMk measurable_id)
  ext s hs
  have hK : Measurable (fun p ↦ K (J p) s) := (K.measurable_coe hs).comp hJ
  have hG : Measurable (fun p : P×E[k] ↦ G ((x,p.1),p.2) s) :=
    (G.measurable_coe hs).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  change ((A.prod B).bind (K ∘ J)) s=((crossoverCholeskyDiagonalFreePathLaw T v:Measure P).bind
    (fun b ↦ F (x,b))) s
  rw [Measure.bind_apply hs (K.measurable.comp hJ).aemeasurable,Measure.bind_apply hs hF.aemeasurable,
    crossoverCholeskyDiagonalFreePathLaw_eq_endpointDensityKernel hT v]
  change (∫⁻ p,K (J p) s ∂A.prod B)=∫⁻ b,F (x,b) s ∂A.bind D
  have hFs : Measurable (fun b ↦ F (x,b) s) := (F.measurable_coe hs).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hK.aemeasurable,Measure.lintegral_bind D.measurable.aemeasurable hFs.aemeasurable]
  apply lintegral_congr
  intro y
  have hPin (z : E[k]) : K (J (y,z)) s=∫⁻ b,G ((x,b),z) s ∂D y := by
    have hGz : Measurable (fun b : P ↦ G ((x,b),z)) :=
      G.measurable.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    change crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,y),z) s=_
    rw [crossoverCholeskyJointEndpointRowKernel_apply]
    exact Measure.bind_apply hs hGz.aemeasurable
  have hReturn (b : P) : F (x,b) s=∫⁻ z,G ((x,b),z) s ∂B := by
    have hGb : Measurable (fun z : E[k] ↦ G ((x,b),z)) :=
      G.measurable.comp (measurable_const.prodMk measurable_id)
    change crossoverFreeCholeskyRowKernel k hT (x,b) s=_
    rw [crossoverFreeCholeskyRowKernel_eq_endpointDensityKernel k hk hT (x,b)]
    exact Measure.bind_apply hs hGb.aemeasurable
  simp_rw [hPin,hReturn]
  exact (lintegral_lintegral_swap (μ:=D y) (ν:=B)
    (f:=fun b z ↦ G ((x,b),z) s) hG.aemeasurable).symm

end NHBandPoisson
