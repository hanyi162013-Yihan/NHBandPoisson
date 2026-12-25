module

public import NHBandPoisson.GinibreRankOneMassPalm
public import NHBandPoisson.GinibreOriginalEigenlineHaarLaw

/-! At each bulk energy with positive density, the physical Palm
projector is the image of the exact mass law and the independent Haar directions. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {l n m : ℕ}
local notation "W" => (1+n)
local notation "L" => (l+1)
local notation "E" => EigenpairMark W L
local notation "R" => Fin 1⊕Fin m

def ginibreRankOneFullHaarPalm (d : R≃Site W L)
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) : Measure E :=
  ((ginibreRankOneHaarMassPalm d q a).prod (Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W)))).map
    (fun p ↦ ginibreEigenlineFromBlockDirections ((a,p.1),p.2))

theorem lintegral_ginibreRankOneFullHaarPalm (d : R≃Site W L)
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (f : E→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,f p ∂ginibreRankOneFullHaarPalm d q a)=
      ∫⁻ m,∫⁻ u,f (ginibreEigenlineFromBlockDirections ((a,m),u))
        ∂Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W)) ∂ginibreRankOneHaarMassPalm d q a := by
  let T (p : (Fin L→ℝ)×(Fin L→Fin W→ℂ)) := ginibreEigenlineFromBlockDirections ((a,p.1),p.2)
  have hT : Measurable T := measurable_ginibreEigenlineFromBlockDirections.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  unfold ginibreRankOneFullHaarPalm
  rw [lintegral_map hf hT]
  change (∫⁻ p,(f∘T) p ∂_)=_
  exact lintegral_prod _ (hf.comp hT).aemeasurable

set_option maxHeartbeats 5600000 in
theorem lintegral_ginibreOriginalRightCount_eq_HaarMassMeasure (f : E→ℝ≥0∞) (hf : Measurable f) :
    let d := crossoverRankOneRingLayout l n
    let q := schurFlagRingPivots d (by omega : 1≤W)
    let κ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
    (∫⁻ p,f p ∂rightEigenpairCountingMeasure W L)=
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+(crossoverRankOneRingSize l n-1)) 1) *
        ∫⁻ a : ℂ,∫⁻ m,∫⁻ u,f (ginibreEigenlineFromBlockDirections ((a,m),u))
          ∂κ ∂ginibreRankOneHaarMassMeasure d q a := by
  intro d q κ
  let T := @ginibreEigenlineFromBlockDirections W L
  let g (p : ℂ×(Fin L→ℝ)) := ∫⁻ u,f (T (p,u)) ∂κ
  have hg : Measurable g := (hf.comp measurable_ginibreEigenlineFromBlockDirections).lintegral_prod_right'
  rw [lintegral_ginibreOriginalRightCount_eq_massTest f hf]
  change (∫⁻ A : BandMatrix W L,∑ j : BandEigenvalueIndex W L,
    g (orderedEigenvalues A j,markedBlockMass (orderedRightLine A j)) ∂matrixLaw W L)=_
  let I := crossoverRankOneRingSize l n
  have hSize : L*W=I-1+1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (crossoverRankOneRingSize_pos l n))).symm
  have hComp : 1+(I-1)=I-1+1 := Nat.add_comm _ _
  refine (lintegral_crossoverRankOneMarkedCoarea hSize hComp g hg).trans ?_
  apply congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+(I-1)) 1)*·)
  apply lintegral_congr
  intro a
  let F (x : Fin L→ℝ) := g (a,x)
  have hF : Measurable F := hg.comp (measurable_const.prodMk measurable_id)
  let Q := crossoverRankOneSchurBlockMass d
  have hQ : Measurable Q := measurable_crossoverRankOneSchurBlockMass d
  let ν := complexUnitaryHaar (Fin 1⊕Fin (I-1))
  let b := crossoverRankOneHaarProfileWeight d q a
  have hb : Measurable b := measurable_crossoverRankOneHaarProfileWeight d q a
  change (∫⁻ u,b u*F (Q u) ∂ν)=∫⁻ x,F x ∂(ν.withDensity b).map Q
  rw [lintegral_map hF hQ]
  exact (lintegral_withDensity_eq_lintegral_mul _ hb (hF.comp hQ)).symm

end NHBandPoisson
