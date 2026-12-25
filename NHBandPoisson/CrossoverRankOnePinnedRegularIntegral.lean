module

public import NHBandPoisson.CrossoverRankOnePinnedSignedTest

/-! Translation by the winding mean and splitting the paired
variables preserve Lebesgue measure on the free increment space. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ × ℝ
local notation "F" => (Fin l → ℝ) × (Fin l → ℝ)
local notation "P" => C(unitInterval,ℝ)
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOnePinnedCoordinates (m : ℤ) : F ≃ᵐ V :=
  ((MeasurableEquiv.refl (Fin l → ℝ)).prodCongr
    (MeasurableEquiv.addRight (fun _ : Fin l ↦ crossoverRankOneWindingMean (l+1) m))).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)).symm

theorem volume_preserving_crossoverRankOnePinnedCoordinates (m : ℤ) :
    MeasurePreserving (crossoverRankOnePinnedCoordinates (l:=l) m) volume volume := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin l)
  let μ := (volume : Measure (Fin l → ℝ))
  have h : MeasurePreserving (MeasurableEquiv.addRight (fun _ : Fin l ↦
      crossoverRankOneWindingMean (l+1) m)) μ μ := by
    exact measurePreserving_pi (fun _ : Fin l ↦ (volume : Measure ℝ)) (fun _ ↦ volume)
      (fun _ ↦ measurePreserving_add_right (volume : Measure ℝ) (crossoverRankOneWindingMean (l+1) m))
  exact (he.symm e).comp ((MeasurePreserving.id μ).prod h)

theorem crossoverRankOnePinnedCoordinates_pair (m : ℤ) (x : F) :
    crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) (crossoverRankOnePinnedCoordinates m x) =
      fun i ↦ (crossoverRankOneFreeArray x.1 i,crossoverRankOneFreeAngularArray m x i) := by
  let b := crossoverRankOneFreeArray x.1
  let y := crossoverRankOneFreeAngularArray m x
  have hy : (∑ i, y i)=2*Real.pi*(m:ℝ) := by
    simp only [y,crossoverRankOneFreeAngularArray,Finset.sum_add_distrib,sum_crossoverRankOneFreeArray,
      zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact crossoverRankOneWindingMean_mul_length m
  have h := crossoverPinnedScalarPair_free_of_sums b y _ (sum_crossoverRankOneFreeArray x.1) hy
  have hEq : (fun i : Fin l ↦ (b i.castSucc,y i.castSucc))=crossoverRankOnePinnedCoordinates m x := by
    funext i
    unfold b y crossoverRankOneFreeAngularArray crossoverRankOneFreeArray
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    rfl
  rwa [hEq] at h

theorem crossoverRankOnePinnedCoordinates_positive (m : ℤ) (x : F) :
    crossoverPinnedRankOnePositive m (crossoverRankOnePinnedCoordinates m x)=
      crossoverRankOneFreeArray x.1 := by
  unfold crossoverPinnedRankOnePositive
  rw [crossoverRankOnePinnedCoordinates_pair]
  rfl

theorem crossoverRankOnePinnedCoordinates_angle (m : ℤ) (x : F) :
    crossoverPinnedRankOneAngle m (crossoverRankOnePinnedCoordinates m x)=
      crossoverRankOneFreeAngularArray m x := by
  unfold crossoverPinnedRankOneAngle
  rw [crossoverRankOnePinnedCoordinates_pair]
  rfl

theorem crossoverRankOnePinnedCoordinates_profile (m : ℤ) (x : F) :
    crossoverPinnedRankOneProfile m (crossoverRankOnePinnedCoordinates m x) =
      unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath x.1) := by
  unfold crossoverPinnedRankOneProfile crossoverRankOneFreeLogPath
  congr 2
  exact Subtype.ext (crossoverRankOnePinnedCoordinates_positive m x)

theorem crossoverPinnedRankOneSignedTest_eq_regular (m : ℤ) (k : ℕ) (a : ℂ)
    (ha : ‖a‖^2<1) (g : P → ℂ) (z : V)
    (hRad : ∀ i, crossoverRankOneRadialMoment k 0 (k+1:ℝ) ((‖a‖^2:ℝ):ℂ)
      (crossoverRankOneAngularFactor (crossoverPinnedRankOneAngle m z (Prev i))
        (crossoverPinnedRankOneAngle m z i))≠0)
    (hD : IsUnit (crossoverRankOneRegularSiteEdge
      (crossoverPinnedRankOnePositive m z) (crossoverPinnedRankOneAngle m z)
      (crossoverRankOneFiniteRegularMean k a (crossoverPinnedRankOneAngle m z)) a).det) :
    let b := crossoverPinnedRankOnePositive m z
    let y := crossoverPinnedRankOneAngle m z
    let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
    crossoverPinnedRankOneSignedTest m k a g z =
      (Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) b):ℂ)*crossoverRankOneOrdinaryRadialProduct k (‖a‖^2) y*
        (((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
          (crossoverRankOneCanonicalBorder b y D).det)*g (crossoverPinnedRankOneProfile m z) := by
  intro b y D
  let Q₀ := (crossoverPinnedPhysicalRadialChart m z).siteComplement
  have hy : (∑ i, y i)=2*Real.pi*(m:ℝ) := sum_crossoverPinnedScalarPair_snd _ _
  have hQ₀ := (crossoverPinnedPhysicalRadialChart m z).siteCompletion
  unfold crossoverPinnedRankOneSignedTest
  change (Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) b):ℂ)*crossoverRankOneSignedRadialIntegral k a b y*
    g (crossoverPinnedRankOneProfile m z)=_
  rw [crossoverRankOneSignedRadialIntegral_eq_physical b y m hy Q₀ hQ₀,
    crossoverRankOnePhysicalRegularRadialIntegral_eq_of_unitary b y m hy Q₀ hQ₀ k a ha hRad hD,
    crossoverRankOneCanonicalBorder_det a ha b y D hD]
  ring

set_option maxHeartbeats 1800000 in
theorem integral_crossoverPinnedRankOneRegularTest_eq_free (m : ℤ) (k : ℕ) (a : ℂ)
    (ha : ‖a‖^2<1) (ρ : ℝ) (g : P → ℂ)
    (hReg : ∀ (b y : J → ℝ), (∀ i, |b i|+|y i|≤ρ) →
      (∀ i, crossoverRankOneRadialMoment k 0 (k+1:ℝ) ((‖a‖^2:ℝ):ℂ)
        (crossoverRankOneAngularFactor (y (Prev i)) (y i))≠0) ∧
      IsUnit (crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a).det) :
    (∫ z : V, (crossoverPinnedRankOneRegularChart m ρ).indicator
      (crossoverPinnedRankOneSignedTest m k a g) z) =
      ∫ x : F, crossoverRankOnePhysicalFreeRegularTest ρ k a m g x
        ∂(volume : Measure (Fin l → ℝ)).prod volume := by
  rw [← (volume_preserving_crossoverRankOnePinnedCoordinates (l:=l) m).integral_comp']
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  let z := crossoverRankOnePinnedCoordinates m x
  have hb := crossoverRankOnePinnedCoordinates_positive m x
  have hy := crossoverRankOnePinnedCoordinates_angle m x
  have hP := crossoverRankOnePinnedCoordinates_profile m x
  have hChart : z∈crossoverPinnedRankOneRegularChart m ρ ↔ x∈crossoverRankOneFreeRegularChart ρ m := by
    unfold crossoverPinnedRankOneRegularChart crossoverRankOneFreeRegularChart
    simp only [mem_setOf_eq,z,hb,hy]
  change (crossoverPinnedRankOneRegularChart m ρ).indicator (crossoverPinnedRankOneSignedTest m k a g) z=_
  by_cases hz : z∈crossoverPinnedRankOneRegularChart m ρ
  · obtain ⟨hR,hD⟩ := hReg (crossoverPinnedRankOnePositive m z) (crossoverPinnedRankOneAngle m z) hz
    rw [indicator_of_mem hz,crossoverPinnedRankOneSignedTest_eq_regular m k a ha g z hR hD,
      crossoverRankOnePhysicalFreeRegularTest,indicator_of_mem (hChart.mp hz)]
    dsimp only
    rw [hb,hy,hP]
  · rw [indicator_of_notMem hz,crossoverRankOnePhysicalFreeRegularTest,
      indicator_of_notMem (fun h ↦ hz (hChart.mpr h))]

end NHBandPoisson
