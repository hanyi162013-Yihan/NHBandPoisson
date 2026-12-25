module

public import NHBandPoisson.GinibreEigenlineHaarDisintegration
public import NHBandPoisson.CrossoverRankOneMarkedCoarea

/-! The original right eigenpair counting measure is recovered from
the rank-one Schur mass coarea and independent Haar block directions. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {l n : ℕ}
local notation "W" => (1+n)
local notation "L" => (l+1)
local notation "M" => BandMatrix W L
local notation "B" => BandEigenvalueIndex W L
local notation "E" => EigenpairMark W L

private theorem ae_ginibreOriginalRightCounting_good :
    ∀ᵐ p ∂rightEigenpairCountingMeasure W L,
      p.2∈lineProjector '' {v | totalMass v=1} ∧ ∀ b,0<markedBlockMass p.2 b := by
  let S := lineProjector '' {v : BandVector W L | totalMass v=1}
  have hS : MeasurableSet S := (isCompact_unitVectors.image continuous_lineProjector).isClosed.measurableSet
  have hSet : MeasurableSet {p : E | p.2∈S ∧ ∀ b,0<markedBlockMass p.2 b} := by
    rw [show {p : E | p.2∈S ∧ ∀ b,0<markedBlockMass p.2 b}=
      Prod.snd ⁻¹' S ∩ ⋂ b : Fin L,{p | 0<markedBlockMass p.2 b} by ext p; simp]
    exact (measurable_snd hS).inter (MeasurableSet.iInter fun b ↦
      measurableSet_lt measurable_const ((continuous_markedBlockMass b).measurable.comp measurable_snd))
  have hN : 0<L*W := by positivity
  have he : L*W=L*W-1+1 := (Nat.sub_add_cancel (Nat.succ_le_of_lt hN)).symm
  have hm : 1+(L*W-1)=L*W-1+1 := Nat.add_comm _ _
  unfold rightEigenpairCountingMeasure
  rw [ae_finsetSum_measure_iff]
  intro j _
  apply (ae_map_iff (measurable_indexedRightEigenpair j).aemeasurable hSet).mpr
  filter_upwards [ae_charpoly_separable (ℓ:=L) (by omega : 0<W),
    ae_crossoverRankOneMarkedBlockMass_pos he hm] with A hA hPositive
  obtain ⟨v,hv,_,hP⟩ := orderedRightLine_spec hA j
  exact ⟨⟨v,hv,hP.symm⟩,hPositive j⟩

theorem map_prod_ginibreEigenlineFromBlockDirections_eq_rightCount :
    (((rightEigenpairCountingMeasure W L).map spectralAndBlockMasses).prod
      (Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W)))).map
      ginibreEigenlineFromBlockDirections=rightEigenpairCountingMeasure W L := by
  let μ := rightEigenpairCountingMeasure W L
  let C := (W*L:ℕ)
  have hC₀ : 0<C := Nat.mul_pos (by omega : 0<W) l.succ_pos
  have hC : (0:ℝ≥0∞)<(C:ℝ≥0∞) := by exact_mod_cast hC₀
  have hμ : (C:ℝ≥0∞) • rightEigenpairIntensity W L=μ := by
    unfold rightEigenpairIntensity μ
    rw [smul_smul,ENNReal.mul_inv_cancel hC.ne' (ENNReal.natCast_ne_top _),one_smul]
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  have hInv (U : Fin L→ComplexUnitary (Fin W)) : μ.map (unitaryBlockMark U)=μ := by
    have hU : Measurable (unitaryBlockMark U) := measurable_conjugateEigenpairMark _
    rw [← hμ,Measure.map_smul _ hU.aemeasurable,map_rightEigenpairIntensity_unitaryBlockMark]
  exact map_prod_ginibreEigenlineFromBlockDirections_eq_of_invariant μ (by omega) hInv
    (ae_ginibreOriginalRightCounting_good (l:=l) (n:=n))

theorem lintegral_ginibreOriginalRightCount_eq_massTest (f : E→ℝ≥0∞) (hf : Measurable f) :
    let κ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
    (∫⁻ p,f p ∂rightEigenpairCountingMeasure W L)=
      ∫⁻ A : M,∑ j : B,∫⁻ u,
        f (ginibreEigenlineFromBlockDirections ((orderedEigenvalues A j,markedBlockMass (orderedRightLine A j)),u))
        ∂κ ∂matrixLaw W L := by
  intro κ
  let μ := rightEigenpairCountingMeasure W L
  let F := @ginibreEigenlineFromBlockDirections W L
  let g (z : ℂ×(Fin L→ℝ)) := ∫⁻ u,f (F (z,u)) ∂κ
  have hF : Measurable F := measurable_ginibreEigenlineFromBlockDirections
  have hg : Measurable g := (hf.comp hF).lintegral_prod_right'
  have hLaw : ((μ.map spectralAndBlockMasses).prod κ).map F=μ :=
    map_prod_ginibreEigenlineFromBlockDirections_eq_rightCount (l:=l) (n:=n)
  calc
    _ = ∫⁻ p,f p ∂((μ.map spectralAndBlockMasses).prod κ).map F :=
      congrArg (fun ρ : Measure E ↦ ∫⁻ p,f p ∂ρ) hLaw.symm
    _ = ∫⁻ z,g z ∂μ.map spectralAndBlockMasses := by
      rw [lintegral_map hf hF]
      change (∫⁻ p,(f∘F) p ∂(μ.map spectralAndBlockMasses).prod κ)=_
      exact lintegral_prod _ (hf.comp hF).aemeasurable
    _ = ∫⁻ p,g (spectralAndBlockMasses p) ∂μ := lintegral_map hg measurable_spectralAndBlockMasses
    _ = _ := by
      let G (p : E) := g (spectralAndBlockMasses p)
      have hG : Measurable G := hg.comp measurable_spectralAndBlockMasses
      change (∫⁻ p,G p ∂μ)=∫⁻ A : M,∑ j : B,G (indexedRightEigenpair j A) ∂matrixLaw W L
      unfold μ rightEigenpairCountingMeasure
      rw [lintegral_finsetSum_measure]
      have hMap (j : B) : (∫⁻ p,G p ∂(matrixLaw W L).map (indexedRightEigenpair j))=
          ∫⁻ A,(G∘indexedRightEigenpair j) A ∂matrixLaw W L :=
        lintegral_map hG (measurable_indexedRightEigenpair j)
      simp_rw [hMap]
      exact (lintegral_finsetSum _ fun j _ ↦ hG.comp (measurable_indexedRightEigenpair j)).symm

end NHBandPoisson
