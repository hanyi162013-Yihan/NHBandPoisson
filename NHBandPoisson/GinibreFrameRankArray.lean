module

public import NHBandPoisson.HermitianLastCoordinateSplit
public import NHBandPoisson.FiniteMeasurePiProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Separating the last row of every site preserves the free coordinate volume. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

instance instSigmaFiniteVolumeHermitianMatrixCoordinates (k : ℕ) :
    SigmaFinite (volume : Measure (HermitianMatrixCoordinates k)) := by
  change SigmaFinite ((volume : Measure (Fin k → ℝ)).prod
    (volume : Measure (FlagLowerEntry k → ℂ)))
  infer_instance

variable {k n : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates k)
local notation "Y" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "D" => (Fin n → ℝ)
local notation "Z" => (Fin n → Fin k → ℂ)

def ginibreFrameRankAssemble (x : X) (a : D) (z : Z) : Y :=
  fun i ↦ (hermitianLastCoordinateSplitEquiv k).symm (a i,(z i,x i))

def ginibreFrameRankReadout (y : Y) : X × (D × Z) :=
  let E (i : Fin n) := hermitianLastCoordinateSplitEquiv k (y i)
  ((fun i ↦ (E i).2.2), ((fun i ↦ (E i).1), fun i ↦ (E i).2.1))

@[simp] theorem ginibreFrameRankReadout_assemble (x : X) (a : D) (z : Z) :
    ginibreFrameRankReadout (ginibreFrameRankAssemble x a z)=(x,(a,z)) := by
  simp only [ginibreFrameRankReadout,ginibreFrameRankAssemble,MeasurableEquiv.apply_symm_apply]

@[simp] theorem ginibreFrameRankAssemble_readout (y : Y) :
    ginibreFrameRankAssemble (ginibreFrameRankReadout y).1 (ginibreFrameRankReadout y).2.1
      (ginibreFrameRankReadout y).2.2=y := by
  funext i
  simp only [ginibreFrameRankReadout,ginibreFrameRankAssemble,Prod.mk.eta,MeasurableEquiv.symm_apply_apply]

theorem measurable_ginibreFrameRankReadout :
    Measurable (ginibreFrameRankReadout (k:=k) (n:=n)) := by
  have h (i : Fin n) : Measurable (fun y : Y ↦ hermitianLastCoordinateSplitEquiv k (y i)) :=
    (hermitianLastCoordinateSplitEquiv k).measurable.comp (measurable_pi_apply i)
  exact (measurable_pi_iff.mpr fun i ↦ (h i).snd.snd).prodMk
    ((measurable_pi_iff.mpr fun i ↦ (h i).fst).prodMk
      (measurable_pi_iff.mpr fun i ↦ (h i).snd.fst))

theorem measurePreserving_ginibreFrameRankAssemble :
    MeasurePreserving (fun p : X × (D × Z) ↦ ginibreFrameRankAssemble p.1 p.2.1 p.2.2)
      volume volume := by
  let A := ℝ
  let B := Fin k → ℂ
  let C := HermitianMatrixCoordinates k
  let E := hermitianLastCoordinateSplitEquiv k
  let P : X × (D × Z) ≃ᵐ D × (Z × X) :=
    (MeasurableEquiv.prodComm : X × (D × Z) ≃ᵐ (D × Z) × X).trans MeasurableEquiv.prodAssoc
  have hP : MeasurePreserving P volume volume := volume_preserving_prodAssoc.comp
    (measurePreserving_swap (μ:=(volume : Measure X)) (ν:=(volume : Measure (D×Z))))
  have h₁ : MeasurePreserving (fun p : Z × X ↦ fun i ↦ (p.1 i,p.2 i)) volume volume :=
    measurePreserving_pi_prod_assemble (fun _ : Fin n ↦ (volume : Measure B))
      (fun _ ↦ (volume : Measure C))
  have h₂ : MeasurePreserving (fun p : D × (Fin n → B × C) ↦ fun i ↦ (p.1 i,p.2 i))
      volume volume :=
    measurePreserving_pi_prod_assemble (fun _ : Fin n ↦ (volume : Measure A))
      (fun _ ↦ (volume : Measure (B×C)))
  have h₃ : MeasurePreserving (fun p : Fin n → A × (B × C) ↦ fun i ↦ E.symm (p i)) volume volume :=
    measurePreserving_pi _ _ (fun _ : Fin n ↦ (volume_preserving_hermitianLastCoordinateSplitEquiv k).symm E)
  exact h₃.comp (h₂.comp (((MeasurePreserving.id (volume : Measure D)).prod h₁).comp hP))

theorem lintegral_ginibreFrameRankAssemble {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y)=∫⁻ x : X, ∫⁻ a : D, ∫⁻ z : Z, f (ginibreFrameRankAssemble x a z) := by
  let H (p : X × (D × Z)) := f (ginibreFrameRankAssemble p.1 p.2.1 p.2.2)
  have hH : Measurable H := hf.comp measurePreserving_ginibreFrameRankAssemble.measurable
  rw [← measurePreserving_ginibreFrameRankAssemble.lintegral_comp hf]
  change (∫⁻ p : X × (D × Z), H p)=_
  have hEq : (∫⁻ p : X × (D × Z), H p)=∫⁻ x : X, ∫⁻ p : D × Z, H (x,p) :=
    lintegral_prod _ hH.aemeasurable
  rw [hEq]
  apply lintegral_congr
  intro x
  have hF : Measurable (fun p : D × Z ↦ H (x,p)) :=
    hH.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hF.aemeasurable

end NHBandPoisson
