module

public import NHBandPoisson.CrossoverArcRegularSpatialFactor
public import NHBandPoisson.CrossoverArcCompanionReferenceIntegral
public import NHBandPoisson.CrossoverArcCompanionFreeWindingChart
public import NHBandPoisson.CrossoverRankOneSchurFreeCoordinates

/-! A Gaussian representation of a tested, signed physical winding sector on
the regular chart, including the translation from pinned angular coordinates. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "U" => Fin l → ℝ
local notation "V" => (Fin l → ℝ) × (Fin l → ℝ)
local notation "P" => Fin l → ℝ × ℝ
local notation "Ω" => (J → ℝ) × (J → ℝ)

def crossoverArcFreeToPinned (m : ℤ) : V ≃ᵐ P :=
  ((MeasurableEquiv.refl U).prodCongr (MeasurableEquiv.addLeft (fun _ : Fin l ↦ crossoverRankOneWindingMean (l+1) m))).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)).symm

theorem measurePreserving_crossoverArcFreeToPinned (m : ℤ) :
    MeasurePreserving (crossoverArcFreeToPinned (l:=l) m) ((volume : Measure U).prod volume) volume := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)
  have he := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin l)
  exact (he.symm e).comp ((MeasurePreserving.id (volume : Measure U)).prod (measurePreserving_add_left (volume : Measure U) _))

theorem crossoverArcFreeToPinned_arrays (m : ℤ) (x : V) :
    crossoverPinnedRankOnePositive m (crossoverArcFreeToPinned m x)=crossoverRankOneFreeArray x.1 ∧
    crossoverPinnedRankOneAngle m (crossoverArcFreeToPinned m x)=crossoverRankOneFreeAngularArray m x := by
  let d : U := fun _ ↦ crossoverRankOneWindingMean (l+1) m
  have hx : crossoverArcFreeToPinned m x=(fun i ↦ (x.1 i,x.2 i+d i)) := by
    funext i
    change (x.1 i,d i+x.2 i)=(x.1 i,x.2 i+d i)
    rw [add_comm]
  rw [hx]
  have hy := crossoverRankOneRealWindingArray_translate_free m x.1 x.2
  have he := crossoverRankOneFreeCoordinates_pair m (x.1,fun i ↦ x.2 i+d i)
  dsimp only at he hy
  unfold crossoverPinnedRankOnePositive crossoverPinnedRankOneAngle
  rw [he,hy]
  exact ⟨rfl,rfl⟩

def crossoverArcRegularSpatialTest (ρ : ℝ) (k : ℕ) (m : ℤ)
    (a g : J→ℂ) (w gauge : ℂ) (f : P→ℂ) : V→ℂ :=
  (crossoverRankOneFreeRegularChart ρ m).indicator fun x ↦
    let b := crossoverRankOneFreeArray x.1
    let y := crossoverRankOneFreeAngularArray m x
    let v := crossoverArcSpatialBlockPinAction (k+1) a (crossoverArcPhysicalMassShares b)-2*gauge.re
    crossoverArcPhysicalSpatialMultiplier k a g w v b y*
      crossoverArcCenteredCompanionReadout b y a g w (crossoverArcCompanionRadialMean k a g w y)*
      f (crossoverArcFreeToPinned m x)

theorem measurable_crossoverArcRegularSpatialTest (hl : 3≤l+1) (ρ : ℝ) (k : ℕ) (m : ℤ)
    (a g : J→ℂ) (w gauge : ℂ) {f : P→ℂ} (hf : Measurable f) :
    Measurable (crossoverArcRegularSpatialTest ρ k m a g w gauge f) := by
  let b (x : V) := crossoverRankOneFreeArray x.1
  let y := crossoverRankOneFreeAngularArray (l:=l) m
  have hb : Measurable b := (continuous_crossoverRankOneFreeArray.comp continuous_fst).measurable
  have hy : Measurable y := (continuous_crossoverRankOneFreeAngularArray m).measurable
  have hp : Measurable (fun t : J→ℝ ↦ crossoverArcSpatialBlockPinAction (k+1) a t) := by
    unfold crossoverArcSpatialBlockPinAction crossoverRankOneAverageMass
    fun_prop
  have hv := (hp.comp (measurable_crossoverArcPhysicalMassShares.comp hb)).sub_const (2*gauge.re)
  have hM := measurable_crossoverArcPhysicalSpatialMultiplier hl k a g w hv hb hy
  have hR := (measurable_crossoverArcCompanionRadialMean k a g w).comp hy
  have hD := continuous_id.matrix_det.measurable.comp (measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy hR)
  have hN := continuous_id.matrix_det.measurable.comp (measurable_crossoverArcCenteredCompanionMatrix hl a g w hb hy hR)
  have hJ := Complex.continuous_ofReal.measurable.comp (continuous_crossoverRankOnePhysicalReciprocalJacobian.measurable.comp hb)
  exact ((hM.mul ((hJ.mul (hN.div hD)).div_const _)).mul (hf.comp (crossoverArcFreeToPinned m).measurable)).indicator
    (measurableSet_crossoverRankOneFreeRegularChart ρ m)

theorem exists_integral_crossoverArcCompanionPinnedSignedFactor_regular_eq_gaussian :
    ∃ r q : ℝ, 0<r ∧ 0<q ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ,3≤l+1 → ∀ ρ≤r, ∀ m : ℤ,
      ∀ (a g : Fin (l+1)→ℂ) (w gauge : ℂ), (∀ i,‖a i+w*g i‖^2≤q) →
      ∀ (f : (Fin l→ℝ×ℝ)→ℂ), Measurable f →
      let W := (k+1:ℝ)
      let ν := crossoverGaussianBlockLaw (l+1)
      let T := crossoverRankOneFreeReferenceCoordinates (l:=l) 0 W
      let L := crossoverArcCenteredCompanionReferenceLikelihood (l:=l) k m
      let Q := crossoverArcRegularSpatialTest ρ k m a g w gauge f
      (∫ z, (crossoverPinnedRankOneRegularChart m ρ).indicator
        (fun u ↦ crossoverArcCompanionPinnedSignedFactor m k a g w gauge u*f u) z) =
        (crossoverRankOnePhysicalNormalization l k 0:ℂ)*(crossoverRankOneReferenceWindingWeight 0 W (l+1) m:ℂ)*
          ∫ z, L (T z)*Q (T z) ∂ν.prod ν := by
  obtain ⟨r,q,hr,hq,N,H⟩ := exists_crossoverArcCompanionSignedFactor_eq_regular_product
  refine ⟨r,q,hr,hq,N,?_⟩
  intro k hk l hl ρ hρ m a g w gauge hsrc f hf W ν T L Q
  let e := crossoverArcFreeToPinned (l:=l) m
  rw [← (measurePreserving_crossoverArcFreeToPinned (l:=l) m).integral_comp e.measurableEmbedding]
  rw [← integral_crossoverArcCenteredCompanionReferenceProduct_freeWinding_mul_test hl k m Q
    (measurable_crossoverArcRegularSpatialTest hl ρ k m a g w gauge hf)]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  obtain ⟨hb,hy⟩ := crossoverArcFreeToPinned_arrays m x
  have hMem : crossoverArcFreeToPinned m x ∈ crossoverPinnedRankOneRegularChart m ρ ↔ x∈crossoverRankOneFreeRegularChart ρ m := by
    unfold crossoverPinnedRankOneRegularChart crossoverRankOneFreeRegularChart
    simp only [mem_ofPred_eq,hb,hy]
  by_cases h : x∈crossoverRankOneFreeRegularChart ρ m
  · have hstep i := (h i).trans hρ
    have hloc i := And.intro (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hstep i))
      (And.intro (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hstep i)) (hsrc i))
    simp only [Q,crossoverArcRegularSpatialTest,indicator_of_mem h,indicator_of_mem (hMem.mpr h),
      crossoverArcCompanionPinnedSignedFactor,hb,hy]
    rw [(H k hk l hl a g w gauge _ _ hloc).2]
    ring
  · simp only [Q,crossoverArcRegularSpatialTest,indicator_of_notMem h,indicator_of_notMem (mt hMem.mp h),mul_zero]

end NHBandPoisson
