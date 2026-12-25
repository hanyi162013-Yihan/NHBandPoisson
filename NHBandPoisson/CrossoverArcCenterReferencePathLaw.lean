module

public import NHBandPoisson.CrossoverArcCenterIdealLimit
public import NHBandPoisson.CrossoverArcReferencePathReadouts

/-! The central reference law on the original finite variables
converges after the exact log and winding path readout. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

def crossoverArcCenterReferenceLaw (l : ℕ) {W : ℝ} (hW : 0<W) : ProbabilityMeasure Ω[l] :=
  (crossoverScalarFrameLaw l (q:=0) (by norm_num) (by norm_num) hW).prod (crossoverRankOneInnovationLaw l)

def crossoverArcCenterReferencePaths {l : ℕ} (W : ℝ) (m : ℤ) (x : Ω[l]) : P×P :=
  (ringIncrementPathReadout (l+1) 1 x.1,crossoverRankOneScalarReferencePath 0 W x.2+crossoverWindingPath m)

theorem continuous_crossoverArcCenterReferencePaths {l : ℕ} (W : ℝ) (m : ℤ) :
    Continuous (crossoverArcCenterReferencePaths (l:=l) W m) :=
  ((continuous_ringIncrementPathReadout _ _).comp continuous_fst).prodMk
    (((continuous_crossoverRankOneScalarReferencePath 0 W).comp continuous_snd).add_const _)

theorem tendsto_crossoverArcCenterReferencePathLaw
    (l : ℕ→ℕ) (hl : ∀ n,2≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    let B := crossoverBrownianBridgePathLaw (3*τ/2)
    Tendsto (fun n ↦ (crossoverArcCenterReferenceLaw (l n) (hW n)).map
      (crossoverArcCenterReferencePaths (W n) m)) atTop
      (𝓝 (B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m)))) := by
  intro B
  let μ (n : ℕ) := crossoverScalarFrameLaw (l n) (q:=0) (by norm_num) (by norm_num) (hW n)
  let ν (n : ℕ) := crossoverRankOneInnovationLaw (l n)
  let X (n : ℕ) := ringIncrementPathReadout (l n+1) 1
  let Y (n : ℕ) (z : Fin (l n+1)→ℝ) := crossoverRankOneScalarReferencePath 0 (W n) z+crossoverWindingPath m
  have hX : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 B) := by
    simpa only [μ,X,B,sub_zero,mul_one] using
      tendsto_crossoverScalarFrameLogPathLaw (fun _ ↦ 0) (q₀:=0) (δ:=1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
        (by intro; norm_num) tendsto_const_nhds l hl hL W hW hWidth hτ.le hRatio
  have hY : Tendsto (fun n ↦ (ν n).map (Y n)) atTop
      (𝓝 (B.map (fun f : P ↦ f+crossoverWindingPath m))) := by
    have h (n : ℕ) := map_crossoverRankOneInnovationLaw_path (q:=0) (δ:=1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hW n) (hl n) m
    have hEq (n : ℕ) : (ν n).map (Y n)=(quadraticRingInterpolatedPathLaw 0 (W n) (l n+1)).map
        (fun f : P ↦ Real.sqrt ((l n+1:ℝ)/W n) • f+crossoverWindingPath m) := by
      simpa only [ν,Y,Nat.cast_succ] using h n
    simp_rw [hEq]
    simpa only [B,sub_zero,mul_one] using
      tendsto_crossoverGaussianWindingPathLaw (fun _ ↦ 0) (q₀:=0) (δ:=1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
        (by intro; norm_num) tendsto_const_nhds l hL W hW hτ.le hRatio m
  have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hX.prodMk_nhds hY)
  have hMap (n : ℕ) : ((μ n).map (X n)).prod ((ν n).map (Y n))=
      (crossoverArcCenterReferenceLaw (l n) (hW n)).map (crossoverArcCenterReferencePaths (W n) m) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,crossoverArcCenterReferenceLaw]
    exact Measure.map_prod_map _ _ (continuous_ringIncrementPathReadout _ _).measurable
      ((continuous_crossoverRankOneScalarReferencePath 0 (W n)).add_const _).measurable
  simpa only [Function.comp_def,hMap] using h

end NHBandPoisson
