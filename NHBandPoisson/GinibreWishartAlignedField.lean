module

public import NHBandPoisson.GinibreScaledWishart
public import NHBandPoisson.ProductGaussianSlices

/-! The exact aligned Wishart shift and normalization for a full radial field. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreWishartShiftedCone (q : ℝ) : Set M :=
  {R | (hermitianMatrixOfCoordinates (hermitianMatrixReadout (R-(q:ℂ) • (1:M)))).PosDef}

theorem measurableSet_ginibreWishartShiftedCone (q : ℝ) :
    MeasurableSet (ginibreWishartShiftedCone (k:=k) q) :=
  (measurableSet_hermitianMatrixOfCoordinates_posDef k).preimage
    ((continuous_hermitianMatrixReadout k).comp (continuous_id.sub continuous_const)).measurable

def ginibreAlignedWishartWeight (q : ℝ) (n : ℕ) (R : M) : ℝ≥0∞ :=
  ENNReal.ofReal ((R+(q:ℂ) • (1:M)).det.re^n)

theorem measurable_ginibreAlignedWishartWeight (q : ℝ) (n : ℕ) :
    Measurable (ginibreAlignedWishartWeight (k:=k) q n) :=
  (((Complex.continuous_re.comp (continuous_id.add continuous_const).matrix_det).pow n).measurable).ennreal_ofReal

def ginibreAlignedWishartMass (w q : ℝ) (k n : ℕ) : ℝ≥0∞ :=
  ginibreWishartTiltMass w k n * ENNReal.ofReal (Real.exp (w*q*k))

theorem ginibreAlignedWishartMass_ne_top (w q : ℝ) (k n : ℕ) :
    ginibreAlignedWishartMass w q k n ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (complexWishartDeterminantTiltMass_ne_top k n)) ENNReal.ofReal_ne_top

theorem measurePreserving_ginibreAlignedWishartShift (w q : ℝ) (hw : 0 < w) (hq : 0 ≤ q) (n : ℕ) :
    MeasurePreserving (fun R : M ↦ R+(q:ℂ) • (1:M))
      ((ginibreScaledWishartLaw w k k).withDensity (ginibreAlignedWishartWeight q n))
      (ginibreAlignedWishartMass w q k n •
        (ginibreScaledWishartLaw w (k+n) k).restrict (ginibreWishartShiftedCone q)) := by
  let T (R : M) := R+(q:ℂ) • (1:M)
  let ν := ginibreScaledWishartLaw w (k+n) k
  let P := ginibreWishartShiftedCone (k:=k) q
  let μ := ginibreScaledWishartLaw w k k
  have hT : Measurable T := (continuous_id.add continuous_const).measurable
  refine ⟨hT, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  change (∫⁻ R, f R ∂(μ.withDensity (ginibreAlignedWishartWeight q n)).map T) =
      ∫⁻ R, f R ∂(ginibreAlignedWishartMass w q k n • ν.restrict P)
  rw [lintegral_map hf hT,lintegral_smul_measure]
  calc
    _ = ∫⁻ R, ginibreAlignedWishartWeight q n R * f (T R) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ (measurable_ginibreAlignedWishartWeight q n) (hf.comp hT)
    _ = _ := by
      rw [← lintegral_indicator (measurableSet_ginibreWishartShiftedCone q)]
      exact lintegral_ginibreScaledWishart_alignedShift w q hw hq n hf

private theorem pi_restrict_const_eq {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (B : Set X) :
    Measure.pi (fun _ : I ↦ μ.restrict B) =
      (Measure.pi (fun _ : I ↦ μ)).restrict (Set.univ.pi (fun _ : I ↦ B)) := by
  apply Measure.pi_eq
  intro S hS
  rw [Measure.restrict_apply (.univ_pi hS)]
  have he : Set.univ.pi S ∩ Set.univ.pi (fun _ : I ↦ B) =
      Set.univ.pi (fun i ↦ S i ∩ B) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_univ_pi]
    exact forall_and.symm
  rw [he,Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hS i)).symm

/-- Every site can be tilted and translated at once, with the exact product normalization. -/
theorem lintegral_ginibreAlignedWishartField {I : Type*} [Fintype I]
    (w q : ℝ) (hw : 0 < w) (hq : 0 ≤ q) (n : ℕ)
    {f : (I → M) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ R : I → M, (∏ i, ginibreAlignedWishartWeight q n (R i)) *
      f (fun i ↦ R i+(q:ℂ) • (1:M)) ∂Measure.pi (fun _ : I ↦ ginibreScaledWishartLaw w k k)) =
      (ginibreAlignedWishartMass w q k n)^(Fintype.card I) *
      ∫⁻ R : I → M in Set.univ.pi (fun _ : I ↦ ginibreWishartShiftedCone q),
        f R ∂Measure.pi (fun _ : I ↦ ginibreScaledWishartLaw w (k+n) k) := by
  let μ := ginibreScaledWishartLaw w k k
  let ν := ginibreScaledWishartLaw w (k+n) k
  let a := ginibreAlignedWishartWeight (k:=k) q n
  let c := ginibreAlignedWishartMass w q k n
  let P := ginibreWishartShiftedCone (k:=k) q
  let T (R : I → M) := fun i ↦ R i+(q:ℂ) • (1:M)
  have hc : c≠∞ := ginibreAlignedWishartMass_ne_top _ _ _ _
  have hProb (p : ℕ) : IsProbabilityMeasure (ginibreScaledWishartLaw w p k) := by
    unfold ginibreScaledWishartLaw
    have hS : Measurable (fun R : M ↦ (w⁻¹:ℝ) • R) := (continuous_id.const_smul w⁻¹).measurable
    exact (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw p k) hS.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure μ := hProb k
  let _ : IsProbabilityMeasure ν := hProb (k+n)
  let _ : IsFiniteMeasure (c • ν.restrict P) := (ν.restrict P).smul_finite hc
  have hp := measurePreserving_ginibreAlignedWishartShift (k:=k) w q hw hq n
  let _ : IsFiniteMeasure (μ.withDensity a) := by
    refine ⟨?_⟩
    have h := hp.measure_preimage (MeasurableSet.univ (α:=M)).nullMeasurableSet
    change (μ.withDensity a) ((fun R : M ↦ R+(q:ℂ) • (1:M)) ⁻¹' univ) =
      (c • ν.restrict P) univ at h
    rw [preimage_univ] at h
    rw [h]
    exact measure_lt_top _ _
  have hPi : MeasurePreserving T (Measure.pi (fun _ : I ↦ μ.withDensity a))
      (Measure.pi (fun _ : I ↦ c • ν.restrict P)) :=
    measurePreserving_pi _ _ (fun _ ↦ hp)
  have ha : Measurable a := measurable_ginibreAlignedWishartWeight _ _
  have haPi : Measurable (fun R : I → M ↦ ∏ i, a (R i)) :=
    Finset.measurable_prod _ (fun i _ ↦ ha.comp (measurable_pi_apply i))
  change (∫⁻ R : I → M, (∏ i, a (R i))*f (T R) ∂Measure.pi (fun _ : I ↦ μ)) =
    c^(Fintype.card I) * ∫⁻ R : I → M, f R ∂(Measure.pi (fun _ : I ↦ ν)).restrict (univ.pi (fun _ : I ↦ P))
  calc
    _ = ∫⁻ R : I → M, (f ∘ T) R
        ∂(Measure.pi (fun _ : I ↦ μ)).withDensity (fun R : I → M ↦ ∏ i, a (R i)) :=
      (lintegral_withDensity_eq_lintegral_mul _ haPi (hf.comp hPi.measurable)).symm
    _ = _ := by
      rw [pi_withDensity_coordinate_product _ _ (fun _ ↦ ha)]
      change (∫⁻ R : I → M, f (T R) ∂Measure.pi (fun _ : I ↦ μ.withDensity a)) = _
      rw [hPi.lintegral_comp hf,
        pi_smul_finite_measures _ _ (fun _ ↦ hc),lintegral_smul_measure,smul_eq_mul,
        Finset.prod_const,Finset.card_univ,pi_restrict_const_eq ν P]

end NHBandPoisson
