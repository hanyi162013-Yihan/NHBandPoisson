module

public import NHBandPoisson.GinibreEigenlineBlockOrbit

/-! For block-unitary invariant eigenline laws, the spectral marks
and block masses together with independent Haar directions recover
the law of the full rank-one projector. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

def ginibreEigenlineFromBlockDirections
    (p : (ℂ×(Fin L→ℝ))×(Fin L→Fin W→ℂ)) : EigenpairMark W L :=
  (p.1.1,lineProjector (ginibreVectorOfBlockMass p.1.2 p.2).ofLp)

theorem measurable_ginibreEigenlineFromBlockDirections :
    Measurable (ginibreEigenlineFromBlockDirections (W:=W) (L:=L)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (continuous_lineProjector.measurable.comp ?_)
  apply measurable_pi_iff.mpr
  rintro ⟨b,i⟩
  exact (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply b).comp (measurable_snd.comp measurable_fst)))).mul
    ((measurable_pi_apply i).comp ((measurable_pi_apply b).comp measurable_snd))

set_option maxHeartbeats 6100000 in
theorem map_prod_ginibreEigenlineFromBlockDirections_eq_of_invariant
    (μ : Measure (EigenpairMark W L)) [IsFiniteMeasure μ] (hW : 0<W)
    (hInv : ∀ U : Fin L→ComplexUnitary (Fin W),μ.map (unitaryBlockMark U)=μ)
    (hGood : ∀ᵐ p ∂μ,p.2 ∈ lineProjector '' {v | totalMass v=1} ∧ ∀ b,0<markedBlockMass p.2 b) :
    ((μ.map spectralAndBlockMasses).prod (Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W)))).map
      ginibreEigenlineFromBlockDirections=μ := by
  let ν := blockUnitaryHaar W L
  let κ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
  let G (q : EigenpairMark W L×(Fin L→ComplexUnitary (Fin W))) := unitaryBlockMark q.2 q.1
  let F := ginibreEigenlineFromBlockDirections (W:=W) (L:=L)
  let T := Prod.map (spectralAndBlockMasses (W:=W) (L:=L)) (id : (Fin L→Fin W→ℂ)→_)
  have hG : Measurable G := measurable_unitaryBlockMark
  have hF : Measurable F := measurable_ginibreEigenlineFromBlockDirections
  have hT : Measurable T := measurable_spectralAndBlockMasses.prodMap measurable_id
  have hLaw : ∀ᵐ p ∂μ,ν.map (fun U ↦ G (p,U))=κ.map (fun u ↦ F (T (p,u))) := by
    filter_upwards [hGood] with p hp
    obtain ⟨v,_,he⟩ := hp.1
    have hv (b : Fin L) : 0<blockMass v b := by
      rw [← markedBlockMass_lineProjector,he]
      exact hp.2 b
    have hm : (fun b ↦ markedBlockMass p.2 b)=blockMass v := by
      funext b
      rw [← he,markedBlockMass_lineProjector]
    have hp' : (p.1,lineProjector v)=p := Prod.ext rfl he
    have h₁ : (fun U ↦ G (p,U))=(fun U ↦ unitaryBlockMark U (p.1,lineProjector v)) :=
      funext fun U ↦ congrArg (unitaryBlockMark U) hp'.symm
    have h₂ : (fun u ↦ F (T (p,u)))=(fun u ↦ (p.1,lineProjector (ginibreVectorOfBlockMass (blockMass v) u).ofLp)) := by
      funext u
      change (p.1,lineProjector (ginibreVectorOfBlockMass (fun b ↦ markedBlockMass p.2 b) u).ofLp)=_
      rw [hm]
    rw [h₁,h₂]
    exact map_blockUnitaryHaar_unitaryBlockMark_fullProjector hW p.1 v hv
  have hRandom : (μ.prod ν).map G=μ := map_prod_unitaryBlockMark_of_invariant μ hInv
  have hMap : (μ.prod κ).map T=(μ.map spectralAndBlockMasses).prod κ := by
    unfold T
    rw [← Measure.map_prod_map _ _ measurable_spectralAndBlockMasses measurable_id,Measure.map_id]
  change (((μ.map spectralAndBlockMasses).prod κ).map F)=μ
  rw [← hMap,Measure.map_map hF hT]
  conv_rhs => rw [← hRandom]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (hF.comp hT),lintegral_map hf hG]
  change (∫⁻ x,(f∘F∘T) x ∂μ.prod κ)=∫⁻ x,(f∘G) x ∂μ.prod ν
  rw [lintegral_prod _ (hf.comp (hF.comp hT)).aemeasurable,lintegral_prod _ (hf.comp hG).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hLaw] with p hp
  have h₁ : Measurable (fun U ↦ G (p,U)) := hG.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (fun u ↦ F (T (p,u))) := (hF.comp hT).comp (measurable_const.prodMk measurable_id)
  change (∫⁻ u,f (F (T (p,u))) ∂κ)=∫⁻ U,f (G (p,U)) ∂ν
  rw [← lintegral_map hf h₂,← lintegral_map hf h₁,hp]

theorem map_prod_ginibreEigenlineFromBlockDirections_eq_rightIntensity (hW : 0<W) (hL : 4≤L) :
    (((rightEigenpairIntensity W L).map spectralAndBlockMasses).prod
      (Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W)))).map
      ginibreEigenlineFromBlockDirections=rightEigenpairIntensity W L := by
  have : IsProbabilityMeasure (rightEigenpairIntensity W L) := isProbabilityMeasure_rightEigenpairIntensity hW (by omega)
  exact map_prod_ginibreEigenlineFromBlockDirections_eq_of_invariant _ hW
    map_rightEigenpairIntensity_unitaryBlockMark (ae_rightEigenpairIntensity_positiveBlockProjector hW hL)

end NHBandPoisson
