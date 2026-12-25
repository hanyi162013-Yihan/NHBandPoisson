module

public import NHBandPoisson.SharedIndexProductSampling
public import NHBandPoisson.RingOpenEigenlineProjectorRowsLaw

/-! At a fixed width the entire projector can be expressed using one
fixed finite family of Haar unitaries indexed by representative lines. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I J : Type*} {W : ℕ}

def fixedWidthRotatedProjectorRows (a : I → Fin W → ℂ) (u : I → ComplexUnitary (Fin W)) :
    Fin W × Fin W → I → ℂ :=
  fun rs j ↦ (W : ℂ) * complexDirectionProjector ((u j).val *ᵥ a j) rs.1 rs.2

theorem continuous_fixedWidthRotatedProjectorRows :
    Continuous (fun p : (I → Fin W → ℂ) × (I → ComplexUnitary (Fin W)) ↦
      fixedWidthRotatedProjectorRows p.1 p.2) := by
  apply continuous_pi
  intro rs
  apply continuous_pi
  intro j
  have hV : Continuous (fun p : (I → Fin W → ℂ) × (I → ComplexUnitary (Fin W)) ↦
      (p.2 j).val *ᵥ p.1 j) :=
    (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)).matrix_mulVec
      ((continuous_apply j).comp continuous_fst)
  exact continuous_const.mul (((continuous_apply rs.1).comp hV).mul
    (Complex.continuous_conj.comp ((continuous_apply rs.2).comp hV)))

def fixedWidthHaarProjectorRows (b : I → J) (a : I → Fin W → ℂ) (u : J → ComplexUnitary (Fin W)) :
    Fin W × Fin W → I → ℂ :=
  fixedWidthRotatedProjectorRows a (u ∘ b)

theorem continuous_fixedWidthHaarProjectorRows [TopologicalSpace J] [DiscreteTopology J] :
    Continuous (fun p : ((I → J) × (I → Fin W → ℂ)) × (J → ComplexUnitary (Fin W)) ↦
      fixedWidthHaarProjectorRows p.1.1 p.1.2 p.2) := by
  let R (p : ((I → J) × (I → Fin W → ℂ)) × (J → ComplexUnitary (Fin W))) :=
    (p.1.2, p.2 ∘ p.1.1)
  have hR : Continuous R := by
    refine (continuous_snd.comp continuous_fst).prodMk (continuous_pi fun j ↦ ?_)
    apply continuous_iff_continuousAt.mpr
    intro p
    refine ((continuous_apply (p.1.1 j)).comp continuous_snd).continuousAt.congr_of_eventuallyEq ?_
    have hC := ((continuous_apply j).comp (continuous_fst.comp continuous_fst)).continuousAt (x := p)
    have hEq : ∀ᶠ q in 𝓝 p, q.1.1 j = p.1.1 j := by
      change Tendsto (fun q : ((I → J) × (I → Fin W → ℂ)) × (J → ComplexUnitary (Fin W)) ↦ q.1.1 j)
        (𝓝 p) (𝓝 (p.1.1 j)) at hC
      rw [nhds_discrete J, tendsto_pure] at hC
      exact hC
    filter_upwards [hEq] with q hq
    simp only [comp_apply, hq]
  exact continuous_fixedWidthRotatedProjectorRows.comp hR

theorem map_blockUnitaryHaar_fixedWidthHaarProjectorRows [Fintype I] {L : ℕ}
    (b : I → Fin L) (a : I → Fin W → ℂ) :
    (blockUnitaryHaar W L).map (fixedWidthHaarProjectorRows b a) =
      (Measure.pi (fun _ : I ↦ complexUnitaryHaar (Fin W))).map
        (fixedWidthHaarProjectorRows (sharedIndexRepresentative b) a) := by
  let U := ComplexUnitary (Fin W)
  let M (u : I → U) := fixedWidthRotatedProjectorRows a u
  let E (u : Fin L → U) i := u (b i)
  let R (u : I → U) i := u (sharedIndexRepresentative b i)
  have hM : Measurable M := (continuous_fixedWidthRotatedProjectorRows.comp
    (continuous_const.prodMk continuous_id)).measurable
  have hE : Measurable E := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (b i)
  have hR : Measurable R := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (sharedIndexRepresentative b i)
  change (blockUnitaryHaar W L).map (M ∘ E) =
    (Measure.pi (fun _ : I ↦ complexUnitaryHaar (Fin W))).map (M ∘ R)
  rw [← Measure.map_map hM hE, ← Measure.map_map hM hR]
  exact congrArg (Measure.map M) (map_pi_sharedIndexRepresentative (complexUnitaryHaar (Fin W)) b)

end NHBandPoisson
