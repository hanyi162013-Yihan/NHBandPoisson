module

public import NHBandPoisson.EigenlineBlockDirectionLaw
public import NHBandPoisson.GinibreBlockMassCoupling

/-! A block-unitary orbit of a rank-one eigenline uses independent
Haar directions with the original block masses. The full projector,
including its off-diagonal blocks, is retained. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W L : ℕ}

set_option maxHeartbeats 6100000 in
theorem map_blockUnitaryHaar_unitaryBlockMark_fullProjector (hW : 0<W)
    (z : ℂ) (v : BandVector W L) (hv : ∀ b,0<blockMass v b) :
    (blockUnitaryHaar W L).map (fun U ↦ unitaryBlockMark U (z,lineProjector v))=
      (Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))).map (fun u : Fin L→Fin W→ℂ ↦
        (z,lineProjector (ginibreVectorOfBlockMass (blockMass v) u).ofLp)) := by
  have : Nonempty (Fin W) := ⟨⟨0,hW⟩⟩
  let V (b : Fin L) := normalizedGaussianDirection (fun i ↦ v (b,i))
  have hNorm (b : Fin L) : directionLengthSq (V b)=1 := by
    apply directionLengthSq_normalizedGaussianDirection
    intro h
    exact (hv b).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  let G (b : Fin L) (U : ComplexUnitary (Fin W)) := U.val *ᵥ V b
  let F (U : Fin L→ComplexUnitary (Fin W)) := fun b ↦ G b (U b)
  let T (u : Fin L→Fin W→ℂ) := (z,lineProjector (ginibreVectorOfBlockMass (blockMass v) u).ofLp)
  have hG (b : Fin L) : Measurable (G b) :=
    (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  have hF : Measurable F := measurable_pi_iff.mpr fun b ↦ (hG b).comp (measurable_pi_apply b)
  have hVec : Continuous (fun u : Fin L→Fin W→ℂ ↦ (ginibreVectorOfBlockMass (blockMass v) u).ofLp) := by
    apply continuous_pi
    rintro ⟨b,i⟩
    exact continuous_const.mul ((continuous_apply i).comp (continuous_apply b))
  have hT : Measurable T := measurable_const.prodMk (continuous_lineProjector.measurable.comp hVec.measurable)
  have hMap : (blockUnitaryHaar W L).map F=Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W)) := by
    unfold blockUnitaryHaar F
    rw [Measure.pi_map_pi (fun b ↦ (hG b).aemeasurable)]
    congr 1
    funext b
    exact map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw (hNorm b)
  have hPoint (U : Fin L→ComplexUnitary (Fin W)) : unitaryBlockMark U (z,lineProjector v)=T (F U) := by
    let D := diagonalBlockMatrix (fun b ↦ (U b).val)
    change (z,D*lineProjector v*Dᴴ)=T (F U)
    rw [← lineProjector_mulVec]
    refine Prod.ext rfl (congrArg lineProjector ?_)
    funext ⟨b,i⟩
    have hV : (Real.sqrt (blockMass v b):ℂ) • V b=(fun j ↦ v (b,j)) := by
      apply sqrt_directionLengthSq_smul_normalizedGaussianDirection
      intro h
      exact (hv b).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
    rw [diagonalBlockMatrix_mulVec_block,← hV,Matrix.mulVec_smul]
    rfl
  rw [show (fun U ↦ unitaryBlockMark U (z,lineProjector v))=T∘F from funext hPoint,
    ← Measure.map_map hT hF,hMap]

end NHBandPoisson
