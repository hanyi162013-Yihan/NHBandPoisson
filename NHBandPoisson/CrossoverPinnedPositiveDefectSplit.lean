module

public import NHBandPoisson.CrossoverPinnedDefectDisintegration
public import NHBandPoisson.GinibreFrameClosedCoordinates
public import NHBandPoisson.GinibreTangentFrobeniusVolume

/-! Splitting the free coordinates of a closed positive frame leaves
independent Lebesgue volumes on its defects and retained sites. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Bad[" D "]" => (Finset.erase D (Fin.last n))
local notation "Good[" D "]" => {i : Fin (n+1) // i ∉ insert (Fin.last n) D}

def crossoverPinnedPositiveDefectSplit (D : Finset (Fin (n+1))) :
    (Fin n → X) ≃ᵐ (Bad[D] → X) × (Good[D] → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ X) (crossoverPinnedDefectSiteEquiv D)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ X))

theorem volume_measurePreserving_crossoverPinnedPositiveDefectSplit (D : Finset (Fin (n+1))) :
    MeasurePreserving (crossoverPinnedPositiveDefectSplit (k := k) D) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ X)).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ X) (crossoverPinnedDefectSiteEquiv D))

theorem crossoverPinnedPositiveDefectSplit_closed_bad (D : Finset (Fin (n+1)))
    (x : Fin n → X) (i : Bad[D]) :
    (crossoverPinnedPositiveDefectSplit D x).1 i = ginibreFrameCloseCoordinates x i.val := by
  let j := i.val.castLT (crossoverPinnedDefectSite_val_lt (Finset.ne_of_mem_erase i.property))
  have hj : j.castSucc = i.val := Fin.ext rfl
  have hD : j.castSucc ∈ D := by rw [hj]; exact Finset.mem_of_mem_erase i.property
  have he : crossoverPinnedDefectSiteEquiv D j = .inl i := by
    simp only [crossoverPinnedDefectSiteEquiv,Equiv.coe_fn_mk,dite_eq_left hD]
    exact congrArg Sum.inl (Subtype.ext hj)
  let E := MeasurableEquiv.piCongrLeft (fun _ ↦ X) (crossoverPinnedDefectSiteEquiv D)
  change E x (.inl i) = _
  rw [← he]
  have h := MeasurableEquiv.piCongrLeft_apply_apply (crossoverPinnedDefectSiteEquiv D)
    (β := fun _ ↦ X) x j
  change E x (crossoverPinnedDefectSiteEquiv D j) = x j at h
  rw [h,← hj,ginibreFrameCloseCoordinates,Fin.snoc_castSucc]

theorem crossoverPinnedPositiveDefectSplit_closed_good (D : Finset (Fin (n+1)))
    (x : Fin n → X) (i : Good[D]) :
    (crossoverPinnedPositiveDefectSplit D x).2 i = ginibreFrameCloseCoordinates x i.val := by
  have hi : i.val ≠ Fin.last n := fun h ↦ i.property (Finset.mem_insert.mpr (Or.inl h))
  let j := i.val.castLT (crossoverPinnedDefectSite_val_lt hi)
  have hj : j.castSucc = i.val := Fin.ext rfl
  have hD : j.castSucc ∉ D := fun h ↦ i.property (Finset.mem_insert.mpr (Or.inr (hj ▸ h)))
  have he : crossoverPinnedDefectSiteEquiv D j = .inr i := by
    simp only [crossoverPinnedDefectSiteEquiv,Equiv.coe_fn_mk,dite_eq_right hD]
    exact congrArg Sum.inr (Subtype.ext hj)
  let E := MeasurableEquiv.piCongrLeft (fun _ ↦ X) (crossoverPinnedDefectSiteEquiv D)
  change E x (.inr i) = _
  rw [← he]
  have h := MeasurableEquiv.piCongrLeft_apply_apply (crossoverPinnedDefectSiteEquiv D)
    (β := fun _ ↦ X) x j
  change E x (crossoverPinnedDefectSiteEquiv D j) = x j at h
  rw [h,← hj,ginibreFrameCloseCoordinates,Fin.snoc_castSucc]

theorem crossoverPinnedPositiveDefectSplit_sum (D : Finset (Fin (n+1)))
    (x : Fin n → X) (f : X → ℝ) :
    (∑ i, f (x i)) =
      (∑ i : Bad[D], f ((crossoverPinnedPositiveDefectSplit D x).1 i)) +
        ∑ i : Good[D], f ((crossoverPinnedPositiveDefectSplit D x).2 i) := by
  let e := crossoverPinnedDefectSiteEquiv D
  let T := crossoverPinnedPositiveDefectSplit (k := k) D
  let F : Bad[D] ⊕ Good[D] → X := Sum.elim (T x).1 (T x).2
  have h (i : Fin n) : F (e i)=x i := by
    have hT (j : Bad[D] ⊕ Good[D]) :
        F j = MeasurableEquiv.piCongrLeft (fun _ ↦ X) e x j := by
      cases j <;> rfl
    rw [hT,MeasurableEquiv.piCongrLeft_apply_apply]
  have hEq := Equiv.sum_comp e (fun j ↦ f (F j))
  simp only [h,Fintype.sum_sum_type,F,Sum.elim_inl,Sum.elim_inr] at hEq
  exact hEq

set_option synthInstance.maxSize 256 in
theorem lintegral_crossoverPinnedPositiveDefectSplit_le (D : Finset (Fin (n+1)))
    (J : (Fin n → X) → ℝ≥0∞) (C : ℝ≥0∞)
    (F : (Bad[D] → X) → ℝ≥0∞) (G : (Good[D] → X) → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G)
    (hJ : ∀ x, let z := crossoverPinnedPositiveDefectSplit D x
      J x ≤ C*F z.1*G z.2) :
    (∫⁻ x, J x) ≤ C*(∫⁻ u, F u)*(∫⁻ v, G v) := by
  let A (u : Bad[D] → X) := C*F u
  let H (z : (Bad[D] → X) × (Good[D] → X)) := A z.1*G z.2
  have hA : Measurable A := measurable_const.mul hF
  have hH : Measurable H := (hA.comp measurable_fst).mul (hG.comp measurable_snd)
  refine (lintegral_mono hJ).trans ?_
  change (∫⁻ x, H (crossoverPinnedPositiveDefectSplit D x)) ≤ _
  rw [(volume_measurePreserving_crossoverPinnedPositiveDefectSplit D).lintegral_comp hH]
  change (∫⁻ z : (Bad[D] → X) × (Good[D] → X), A z.1*G z.2
    ∂(volume : Measure (Bad[D] → X)).prod volume) ≤ _
  rw [lintegral_prod_mul hA.aemeasurable hG.aemeasurable,lintegral_const_mul'' _ hF.aemeasurable]

end NHBandPoisson
