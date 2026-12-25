module

public import NHBandPoisson.GinibreTangentFrobeniusVolume
public import NHBandPoisson.RingFreeIncrementVolume
public import NHBandPoisson.DependentRowProduct

/-! The additive tangent chart has the flat free-coordinate volume with an exact constant. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "K" => GinibreHermitianComponent k
local notation "T" => RingIncrements (n+1)
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameTangentFreeCoordinates (x : K → T) : Fin n → X :=
  fun i ↦ ginibrePositiveFrameTangentField x i.castSucc

theorem measurable_ginibreFrameTangentFreeCoordinates :
    Measurable (ginibreFrameTangentFreeCoordinates (k:=k) (n:=n)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_ginibreHermitianTangentOfComponents.comp
  exact measurable_pi_iff.mpr fun p ↦
    ((measurable_pi_apply i).comp continuous_ringFreeIncrements.measurable).comp (measurable_pi_apply p)

private theorem volume_preserving_transpose_real_families {I J : Type*} [Fintype I] [Fintype J] :
    MeasurePreserving (fun x : I → J → ℝ ↦ fun j i ↦ x i j) volume volume := by
  let A := MeasurableEquiv.curry I J ℝ
  let B := MeasurableEquiv.curry J I ℝ
  let R := MeasurableEquiv.piCongrLeft (fun _ : J × I ↦ ℝ) (Equiv.prodComm I J)
  have hA := measurePreserving_curry_const (I:=I) (J:=J) (volume : Measure ℝ)
  have hB := measurePreserving_curry_const (I:=J) (J:=I) (volume : Measure ℝ)
  have hR := volume_measurePreserving_piCongrLeft (fun _ : J × I ↦ ℝ) (Equiv.prodComm I J)
  exact hB.comp (hR.comp (hA.symm A))

private theorem pi_const_smul_hermitianVolume {c : ℝ≥0∞} (hc : c≠⊤) :
    Measure.pi (fun _ : Fin n ↦ c • (volume : Measure X)) =
      c^n • (volume : Measure (Fin n → X)) := by
  let ν (_ : Fin n) := c • (volume : Measure X)
  have hSig (i : Fin n) : SigmaFinite (ν i) := by
    dsimp only [ν]
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ ↦ hc)
  change Measure.pi ν=_
  refine @Measure.pi_eq (Fin n) (fun _ ↦ X) _ _ ν hSig _ ?_
  intro S _
  rw [Measure.smul_apply,smul_eq_mul,volume_pi]
  have he : (Measure.pi (fun _ : Fin n ↦ (volume : Measure X))) (Set.univ.pi S) =
      ∏ i, (volume : Measure X) (S i) :=
    @Measure.pi_pi (Fin n) (fun _ ↦ X) _ _ (fun _ ↦ volume)
      (fun _ ↦ inferInstanceAs (SigmaFinite (volume : Measure X))) S
  rw [he]
  dsimp only [ν]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem map_ginibreFrameTangentFreeCoordinates_pinned :
    (Measure.pi (fun _ : K ↦ pinnedIncrementMeasure n)).map ginibreFrameTangentFreeCoordinates =
      (ginibreFrobeniusCoordinateVolumeFactor k)^n • (volume : Measure (Fin n → X)) := by
  let μ := Measure.pi (fun _ : K ↦ pinnedIncrementMeasure n)
  let U (x : K → T) (p : K) := ringFreeIncrements (x p)
  let V (x : K → Fin n → ℝ) (i : Fin n) (p : K) := x p i
  let H (x : Fin n → K → ℝ) (i : Fin n) := ginibreHermitianTangentOfComponents (x i)
  have hU : MeasurePreserving U μ (volume : Measure (K → Fin n → ℝ)) :=
    measurePreserving_pi _ _ (fun _ : K ↦
      ⟨continuous_ringFreeIncrements.measurable,map_pinnedIncrementMeasure_ringFreeIncrements n⟩)
  have hV : MeasurePreserving V volume volume := volume_preserving_transpose_real_families
  have hH : Measurable H := measurable_pi_iff.mpr fun i ↦
    measurable_ginibreHermitianTangentOfComponents.comp (measurable_pi_apply i)
  have hMap : (volume : Measure (Fin n → K → ℝ)).map H =
      Measure.pi (fun _ : Fin n ↦ ginibreFrobeniusCoordinateVolumeFactor k • (volume : Measure X)) := by
    change (Measure.pi (fun _ : Fin n ↦ (volume : Measure (K → ℝ)))).map
      (fun x i ↦ ginibreHermitianTangentOfComponents (x i))=_
    have hSig (_ : Fin n) : SigmaFinite ((volume : Measure (K → ℝ)).map (ginibreHermitianTangentOfComponents (k:=k))) := by
      rw [volume_map_ginibreHermitianTangentOfComponents,← withDensity_const]
      exact SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ginibreFrobeniusCoordinateVolumeFactor_ne_top k)
    rw [@Measure.pi_map_pi (Fin n) _ (fun _ ↦ K → ℝ) (fun _ ↦ X) _
      (fun _ ↦ volume) _ (fun _ ↦ ginibreHermitianTangentOfComponents) hSig
      (fun _ ↦ measurable_ginibreHermitianTangentOfComponents.aemeasurable)]
    simp only [volume_map_ginibreHermitianTangentOfComponents]
  change μ.map (H ∘ (V ∘ U))=_
  rw [← Measure.map_map hH (hV.measurable.comp hU.measurable),
    ← Measure.map_map hV.measurable hU.measurable,hU.map_eq,hV.map_eq,hMap,
    pi_const_smul_hermitianVolume (ginibreFrobeniusCoordinateVolumeFactor_ne_top k)]

end NHBandPoisson
