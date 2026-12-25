module

public import NHBandPoisson.CrossoverBulkMixedContourBound

/-! The original radial integral is the sum of its signed contour sectors.
On the retained angular chart the empty grid sector is exactly the
rectangular Wishart integral in the heat representation. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "YField" => J→ComplexUnitary F

theorem integral_crossoverBulkSpatialRadial_eq_contourSector_sum (hL : 3≤l+1)
    (w : ℝ≥0) (hw : 0<w) (n : ℕ) (z : F→ℂ) (T : J→M) (a : J→ℂ) (ε : ℝ)
    (Q : Matrix (J×F) F ℂ) (V : Matrix (J×F) (Fin ((k+1)*l)) ℂ)
    (Y : YField) {e : ℝ} (he : 0≤e) (hz : ∀ j,‖z j‖≤e)
    (g : Finset J) (hg : ∀ i∈g,IsUnit (ginibreRingAngularLower Y i).det) :
    let f (R : J→M) := ginibreRingSpatialSpecialRadialFactor z T a ε Q V R Y
    (∫ R : J→M, f R*∏ i,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n
      ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1))) =
      ∑ d ∈ g.powerset,crossoverBulkMixedContourSector (w:ℝ) n z Y g d f := by
  intro f
  rw [integral_crossoverBulkSpatialRadial_eq_mixed_polar hL w hw n z T a ε Q V Y he hz g hg,
    Finset.mul_sum]
  rfl

theorem crossoverBulkMixedContourSector_univ_empty (w : ℝ) (n : ℕ)
    (z : F→ℂ) (Y : YField) (f : (J→M)→ℂ) :
    crossoverBulkMixedContourSector w n z Y Finset.univ ∅ f =
      ginibreRingRadialReplacementPrefactor w n z Y *
        ∫ R : J→M,f (fun i ↦ R i-ginibreRingRadialShift z Y i)
          ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw w (k+1+n) (k+1)) := by
  classical
  unfold crossoverBulkMixedContourSector
  have hP : (∏ i,crossoverBulkRegularRadialSitePrefactor w n z Y i) =
      ginibreRingRadialReplacementPrefactor w n z Y := by
    unfold crossoverBulkRegularRadialSitePrefactor ginibreRingRadialReplacementPrefactor
    simp_rw [mul_comm (((ginibreWishartTiltMass w (k+1) n).toReal:ℂ)) _,mul_assoc,
      Finset.prod_mul_distrib]
    ac_rfl
  rw [hP]
  have hμ : crossoverBulkMixedRadialLaw (k:=k) w n (Finset.univ : Finset J) =
      fun _ ↦ ginibreScaledWishartLaw w (k+1+n) (k+1) := by
    funext i
    simp [crossoverBulkMixedRadialLaw]
  have hRead (t : (∅ : Finset J)→(F×F→Fin ((k+1)*(k+1)+1))) (R : J→M) :
      crossoverBulkMixedRadialReadout Finset.univ ∅ (ginibreRingRadialShift z Y) t R =
        fun i ↦ R i-ginibreRingRadialShift z Y i := by
    funext i
    simp [crossoverBulkMixedRadialReadout]
  simp only [hRead,hμ,Finset.sdiff_self,Finset.prod_empty,mul_one,Fintype.sum_unique]
  rw [Finset.univ_eq_empty,Finset.prod_empty,one_mul]

theorem sub_integral_crossoverBulkSpatialRadial_eq_nonemptyContourSector_sum (hL : 3≤l+1)
    (w : ℝ≥0) (hw : 0<w) (n : ℕ) (z : F→ℂ) (T : J→M) (a : J→ℂ) (ε : ℝ)
    (Q : Matrix (J×F) F ℂ) (V : Matrix (J×F) (Fin ((k+1)*l)) ℂ)
    (Y : YField) {e : ℝ} (he : 0≤e) (hz : ∀ j,‖z j‖≤e)
    (hg : ∀ i,IsUnit (ginibreRingAngularLower Y i).det) :
    let f (R : J→M) := ginibreRingSpatialSpecialRadialFactor z T a ε Q V R Y
    (∫ R : J→M, f R*∏ i,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n
      ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1))) -
      ginibreRingRadialReplacementPrefactor (w:ℝ) n z Y *
        (∫ R : J→M,f (fun i ↦ R i-ginibreRingRadialShift z Y i)
          ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (w:ℝ) (k+1+n) (k+1))) =
      ∑ d ∈ ((Finset.univ : Finset J).powerset.erase ∅),
        crossoverBulkMixedContourSector (w:ℝ) n z Y Finset.univ d f := by
  classical
  intro f
  rw [integral_crossoverBulkSpatialRadial_eq_contourSector_sum hL w hw n z T a ε Q V Y he hz _
    (fun i _ ↦ hg i),← crossoverBulkMixedContourSector_univ_empty]
  exact sub_eq_iff_eq_add.mpr (Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)).symm

end NHBandPoisson
