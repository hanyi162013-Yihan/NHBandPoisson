module

public import NHBandPoisson.CrossoverGaussianWindingPathLimit
public import NHBandPoisson.GinibreFrameTangentGaussian
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Every orthonormal Hermitian component of the additive quadratic
reference has the common crossover time, jointly at any fixed rank. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverHermitianComponentBridgeLaw (k : ℕ) (t : ℝ) :
    ProbabilityMeasure (GinibreHermitianComponent k→P) :=
  ProbabilityMeasure.pi (fun _ : GinibreHermitianComponent k ↦ crossoverBrownianBridgePathLaw t)

def crossoverAdditiveFramePathLaw (k l : ℕ) (q W : ℝ) :
    ProbabilityMeasure (GinibreHermitianComponent k→P) :=
  ProbabilityMeasure.map (⟨ginibrePositiveFrameTangentGaussian k l q W,inferInstance⟩ :
    ProbabilityMeasure (GinibreHermitianComponent k→RingIncrements (l+1)))
      (fun x (i : GinibreHermitianComponent k) ↦ ringIncrementPathReadout (l+1) 1 (x i))

private theorem quadraticRingGaussianIncrementLaw_map_path_unscaled (q : ℝ) {W : ℝ} (hW : 0<W) (l : ℕ) :
    (quadraticRingGaussianIncrementLaw q W l).map (ringIncrementPathReadout (l+1) 1)=
      (quadraticRingInterpolatedPathLaw q W (l+1)).map
        (fun f : P ↦ Real.sqrt ((l+1:ℝ)/W) • f) := by
  let L := (l:ℝ)+1
  let c := Real.sqrt (L/W)
  let d := Real.sqrt (W/L)
  have hL : 0<L := by unfold L; positivity
  have hcd : c*d=1 := by
    unfold c d
    rw [← Real.sqrt_mul (div_nonneg hL.le hW.le)]
    have hRatio : L/W*(W/L)=1 := by field_simp [hW.ne',hL.ne']
    rw [hRatio,Real.sqrt_one]
  apply ProbabilityMeasure.toMeasure_injective
  rw [← quadraticRingGaussianIncrementLaw_map_path q W l]
  simp only [ProbabilityMeasure.toMeasure_map,Nat.cast_add,Nat.cast_one]
  have hMeas : Measurable (fun f : P ↦ c • f) := (continuous_id.const_smul c).measurable
  rw [Measure.map_map hMeas
    (continuous_ringIncrementPathReadout _ _).measurable]
  congr 1
  funext x
  change ringIncrementPathReadout (l+1) 1 x=c • ringIncrementPathReadout (l+1) d x
  ext t
  rw [ContinuousMap.smul_apply,smul_eq_mul,ringIncrementPathReadout_apply,
    ringIncrementPathReadout_apply,← mul_assoc,hcd]

theorem crossoverAdditiveFramePathLaw_eq_pi (k l : ℕ) (q : ℝ) {W : ℝ} (hW : 0<W) :
    crossoverAdditiveFramePathLaw k l q W=
      ProbabilityMeasure.pi (fun _ : GinibreHermitianComponent k ↦
        (quadraticRingInterpolatedPathLaw q W (l+1)).map
          (fun f : P ↦ Real.sqrt ((l+1:ℝ)/W) • f)) := by
  let I := GinibreHermitianComponent k
  let ρ := quadraticRingGaussianIncrementLaw q W l
  let T := ringIncrementPathReadout (l+1) 1
  let s := Real.sqrt ((l+1:ℝ)/W)
  let ν : ProbabilityMeasure (I→RingIncrements (l+1)) :=
    ⟨ginibrePositiveFrameTangentGaussian k l q W,inferInstance⟩
  have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
  have h := quadraticRingGaussianIncrementLaw_map_path_unscaled q hW l
  apply ProbabilityMeasure.toMeasure_injective
  change ((ν.map (fun x i ↦ T (x i))) : Measure (I→P))=_
  rw [ProbabilityMeasure.toMeasure_map ν]
  change (Measure.pi (fun _ : I ↦ (ρ : Measure (RingIncrements (l+1))))).map (fun x i ↦ T (x i)) =
    Measure.pi (fun _ : I ↦ (((quadraticRingInterpolatedPathLaw q W (l+1)).map
      (fun f : P ↦ s • f)) : Measure P))
  have : IsProbabilityMeasure ((ρ : Measure (RingIncrements (l+1))).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hSigma : ∀ _ : I,SigmaFinite ((ρ : Measure (RingIncrements (l+1))).map T) :=
    fun _ ↦ inferInstance
  rw [Measure.pi_map_pi (f:=fun _ : I ↦ T) (hμ:=hSigma) (fun _ ↦ hT.aemeasurable)]
  refine congrArg (Measure.pi (α:=fun _ : I ↦ P)) ?_
  funext _
  exact congrArg (fun B : ProbabilityMeasure P ↦ (B : Measure P)) h

theorem tendsto_crossoverAdditiveFramePathLaw (k : ℕ)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ crossoverAdditiveFramePathLaw k (l n) (q n) (W n)) atTop
      (𝓝 (crossoverHermitianComponentBridgeLaw k (3*τ/(2*(1-q₀))))) := by
  let I := GinibreHermitianComponent k
  let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))
  let Q (n : ℕ) := (quadraticRingInterpolatedPathLaw (q n) (W n) (l n+1)).map
    (fun f : P ↦ Real.sqrt ((l n+1:ℝ)/W n) • f)
  have hZero : crossoverWindingPath 0=0 := by simp [crossoverWindingPath]
  have hId : B.map (fun f : P ↦ f)=B := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_id
  have h := tendsto_crossoverGaussianWindingPathLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio 0
  change Tendsto _ atTop (𝓝 (B.map _)) at h
  simp only [hZero,add_zero,hId] at h
  have hQ : Tendsto Q atTop (𝓝 B) := h
  have hProd : Tendsto (fun n ↦ ProbabilityMeasure.pi (fun _ : I ↦ Q n)) atTop
      (𝓝 (crossoverHermitianComponentBridgeLaw k (3*τ/(2*(1-q₀))))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun _ ↦ hQ)
  exact hProd.congr fun n ↦ (crossoverAdditiveFramePathLaw_eq_pi k (l n) (q n) (hW n)).symm

end NHBandPoisson
