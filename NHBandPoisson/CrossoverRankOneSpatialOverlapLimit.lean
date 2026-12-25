module

public import NHBandPoisson.CrossoverRankOneSpatialOverlap

/-! In a fixed winding sector the actual discrete reference
overlap converges in distribution to the overlap of two
independent Brownian bridges, with the angular winding added. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)
variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOneScalarReferencePath (q W : ℝ) (x : J → ℝ) : P :=
  ringIncrementPathReadout (l+1) 1
    ⟨crossoverRankOneScalarReference q W x,sum_crossoverRankOneScalarReference q W x⟩

theorem continuous_crossoverRankOneScalarReferencePath (q W : ℝ) :
    Continuous (crossoverRankOneScalarReferencePath (l:=l) q W) :=
  (continuous_ringIncrementPathReadout _ _).comp
    ((continuous_crossoverRankOneScalarReference q W).subtype_mk
      (sum_crossoverRankOneScalarReference q W))

def crossoverRankOneInnovationLaw (l : ℕ) : ProbabilityMeasure (Fin (l+1) → ℝ) :=
  ⟨Measure.pi (fun _ : Fin (l+1) ↦ gaussianReal 0 1),inferInstance⟩

theorem map_crossoverRankOneInnovationLaw_path
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    (hW : 0<W) (hL : 2≤l+1) (m : ℤ) :
    (crossoverRankOneInnovationLaw l).map
      (fun x ↦ crossoverRankOneScalarReferencePath q W x+crossoverWindingPath m) =
    (quadraticRingInterpolatedPathLaw q W (l+1)).map
      (fun f : P ↦ Real.sqrt (((l+1:ℕ):ℝ)/W) • f+crossoverWindingPath m) := by
  apply ProbabilityMeasure.toMeasure_injective
  let κ := crossoverScalarARScale q
  let r := crossoverScalarARParameter q
  let X := ringCyclicGaussianPathSample κ r l
  let T := fun f : P ↦ Real.sqrt (((l+1:ℕ):ℝ)/W) • f+crossoverWindingPath m
  obtain ⟨hκ,hr,hd,hb⟩ := crossoverScalarAR_coefficients hq hδ hδ₁ hBulk
  have hLaw := quadraticRingInterpolatedPathLaw_eq_cyclicGaussianSample (q:=q)
    (lt_of_lt_of_le (by norm_num) hκ) (hr.trans_lt (by linarith only [hδ]))
    (by linarith only [hd]) (by linarith only [hb]) hW l
  have hT : Continuous T := by unfold T; fun_prop
  have hX : Continuous X := continuous_ringCyclicGaussianPathSample κ r l
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [hLaw,Measure.map_map hT.measurable hX.measurable]
  congr 1
  funext x
  unfold crossoverRankOneScalarReferencePath
  rw [ringIncrementPathReadout_crossoverRankOneScalarReference hq hδ hδ₁ hBulk hW hL]
  rfl

theorem crossoverRankOneScalarReferencePath_at_site (q W : ℝ) (x : J → ℝ) (m : ℤ) (i : J) :
    (crossoverRankOneScalarReferencePath q W x+crossoverWindingPath m) (quadraticRingSiteTime i) =
      cyclicPrefixValues (fun j ↦ crossoverRankOneScalarReference q W x j+
        crossoverRankOneWindingMean (l+1) m) i := by
  simp only [ContinuousMap.add_apply,crossoverRankOneScalarReferencePath,ringIncrementPathReadout_at_site,
    one_mul,crossoverWindingPath,ContinuousMap.smul_apply,smul_eq_mul,
    cyclicPrefixValues_eq_sum_prefixBonds,Finset.sum_add_distrib,Finset.sum_const,card_prefixBonds,
    nsmul_eq_mul]
  change _+2*Real.pi*(m:ℝ)*((i.val:ℝ)/((l+1:ℕ):ℝ)) =
    _+(i.val:ℝ)*(2*Real.pi*(m:ℝ)/((l+1:ℕ):ℝ))
  ring

theorem crossoverWindingPath_zero : crossoverWindingPath 0=0 := by
  simp [crossoverWindingPath]

theorem crossoverRankOnePhysicalSpatialOverlap_eq_reference_readout
    (q W : ℝ) (x : (J → ℝ)×(J → ℝ)) (m : ℤ) :
    crossoverRankOnePhysicalSpatialOverlap (crossoverRankOneScalarReference q W x.1)
      (fun i ↦ crossoverRankOneScalarReference q W x.2 i+crossoverRankOneWindingMean (l+1) m) =
    crossoverSpatialOverlapReadout (ringPathSiteMean (l+1))
      (crossoverRankOneScalarReferencePath q W x.1,
        crossoverRankOneScalarReferencePath q W x.2+crossoverWindingPath m) := by
  refine crossoverRankOnePhysicalSpatialOverlap_eq_readout _ _ _ _ ?_
    (crossoverRankOneScalarReferencePath_at_site q W x.2 m)
  intro i
  simp only [crossoverRankOneScalarReferencePath,ringIncrementPathReadout_at_site,
    one_mul,cyclicPrefixValues_eq_sum_prefixBonds]

set_option maxHeartbeats 2500000 in
theorem tendsto_crossoverRankOnePhysicalSpatialOverlap_referenceLaw
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ₁ : δ≤1)
    (hq : ∀ n, 0≤q n) (hBulk : ∀ n, q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hl : ∀ n, 2≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))
    Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod
        (crossoverRankOneInnovationLaw (l n))).map (fun x ↦
      crossoverRankOnePhysicalSpatialOverlap (crossoverRankOneScalarReference (q n) (W n) x.1)
        (fun i ↦ crossoverRankOneScalarReference (q n) (W n) x.2 i+
          crossoverRankOneWindingMean (l n+1) m))) atTop
      (𝓝 ((B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m))).map
        (crossoverSpatialOverlapReadout unitIntervalPathMean))) := by
  intro B
  let ν n := crossoverRankOneInnovationLaw (l n)
  let F (n : ℕ) := crossoverRankOneScalarReferencePath (l:=l n) (q n) (W n)
  let G (n : ℕ) := fun x ↦ F n x+crossoverWindingPath m
  have hF (n : ℕ) : Continuous (F n) := continuous_crossoverRankOneScalarReferencePath _ _
  have hG (n : ℕ) : Continuous (G n) := (hF n).add_const _
  have hCast (n : ℕ) : (l n+1:ℝ)=((l n+1:ℕ):ℝ) := by norm_cast
  have hAng : Tendsto (fun n ↦ (ν n).map (G n)) atTop
      (𝓝 (B.map (fun f : P ↦ f+crossoverWindingPath m))) := by
    refine (tendsto_crossoverGaussianWindingPathLaw q hq₀ hq₀' hδ hδ₁ hq hBulk hQL l hL W hW
      hτ hRatio m).congr fun n ↦ ?_
    rw [hCast]
    exact (map_crossoverRankOneInnovationLaw_path (hq n) hδ hδ₁ (hBulk n) (hW n) (hl n) m).symm
  have hPos : Tendsto (fun n ↦ (ν n).map (F n)) atTop (𝓝 B) := by
    have h := tendsto_crossoverGaussianWindingPathLaw q hq₀ hq₀' hδ hδ₁ hq hBulk hQL l hL W hW
      hτ hRatio 0
    have h0 : B.map (fun f : P ↦ f+crossoverWindingPath 0)=B := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [ProbabilityMeasure.toMeasure_map,crossoverWindingPath_zero]
    rw [show crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))=B from rfl,h0] at h
    refine h.congr fun n ↦ ?_
    rw [hCast,← map_crossoverRankOneInnovationLaw_path (hq n) hδ hδ₁ (hBulk n) (hW n) (hl n) 0]
    simp only [crossoverWindingPath_zero,add_zero,F,ν]
  have hPair : Tendsto (fun n ↦ ((ν n).map (F n)).prod ((ν n).map (G n))) atTop
      (𝓝 (B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m)))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hPos.prodMk_nhds hAng)
  let L := fun n ↦ l n+1
  have hLen : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hL
  refine (tendsto_probabilityMeasure_map_crossoverSpatialOverlapReadout L
    (fun n ↦ Nat.succ_pos (l n)) hLen hPair).congr fun n ↦ ?_
  rw [ProbabilityMeasure.map_prod_map _ _ (hF n).measurable (hG n).measurable]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_crossoverSpatialOverlapReadout _).measurable
    ((hF n).measurable.prodMap (hG n).measurable)]
  congr 1
  funext x
  exact (crossoverRankOnePhysicalSpatialOverlap_eq_reference_readout (q n) (W n) x m).symm

end NHBandPoisson
