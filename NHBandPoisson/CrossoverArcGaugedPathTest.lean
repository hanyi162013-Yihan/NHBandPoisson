module

public import NHBandPoisson.CrossoverArcGaugedMomentAssembly

/-! Read a bounded test of the log-mass path from the principal chart
and retain it in the Gaussian winding sum. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "P" => C(unitInterval,ℝ)
local notation "Ω" => (J→ℝ) × (J→ℝ)

/-- A principal-chart test of the real path, which determines the
location sampled according to the right eigenline's block masses. -/
def crossoverArcPinnedLogPathTest (ψ : P→ℂ) (m : ℤ) (z : Fin l→ℝ×ℝ) : ℂ :=
  ψ (crossoverRankOneFreeLogPath ((crossoverArcFreeToPinned m).symm z).1)

theorem measurable_crossoverArcPinnedLogPathTest {ψ : P→ℂ} (hψ : Measurable ψ) (m : ℤ) :
    Measurable (crossoverArcPinnedLogPathTest (l:=l) ψ m) :=
  hψ.comp (continuous_crossoverRankOneFreeLogPath.measurable.comp
    (measurable_fst.comp (crossoverArcFreeToPinned m).symm.measurable))

theorem crossoverArcPinnedLogPathTest_reference (ψ : P→ℂ) (k : ℕ) (m : ℤ) (x : Ω) :
    crossoverArcPinnedLogPathTest ψ m
      (crossoverArcFreeToPinned m (crossoverRankOneFreeReferenceCoordinates 0 (k+1:ℝ) x)) =
    ψ (crossoverArcPhysicalBackgroundPathPair k m x).2.1 := by
  unfold crossoverArcPinnedLogPathTest
  rw [MeasurableEquiv.symm_apply_apply]
  congr 1
  change crossoverRankOneFreeLogPath (crossoverRankOneFreeReferenceCoordinates 0 (k+1:ℝ) x).1=
    crossoverRankOneScalarReferencePath 0 (k+1:ℝ) x.1
  unfold crossoverRankOneFreeLogPath crossoverRankOneScalarReferencePath
  congr 1
  exact Subtype.ext (crossoverRankOneFreeArray_reference_eq _ _ _)

theorem crossoverArcPinnedLogPathTest_eq_free_positive
    (ψ : P→ℂ) (m : ℤ) (z : Fin l→ℝ×ℝ) :
    crossoverArcPinnedLogPathTest ψ m z=ψ (crossoverRankOneFreeLogPath (fun i ↦ (z i).1)) := by
  unfold crossoverArcPinnedLogPathTest
  congr 2

def crossoverArcIntervalGaussianMomentPathTest (ρ : ℝ) (k : ℕ) (w : ℂ) (d : unitInterval)
    (a : J→ℂ) (ψ : P→ℂ) : ℂ :=
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*(k+1:ℝ)))⁻¹:ℝ)
  crossoverArcPhysicalGaussianWindingSum ρ k (fun i ↦ ε*a i)
    (fun i ↦ crossoverArcIntervalMark d (quadraticRingSiteTime i)) (ε*w) (crossoverArcIntervalGauge d a w)
    (crossoverArcPinnedLogPathTest ψ)

def crossoverArcIntervalWindingPathTestError (ρ : ℝ) (k : ℕ) (w : ℂ) (d : unitInterval)
    (a : J→ℂ) (ψ : P→ℂ) : ℂ :=
  let ν := crossoverGaussianBlockLaw (l+1)
  ∑' m : ℤ,(crossoverRankOneReferenceWindingWeight 0 ((k+1:ℕ):ℝ) (l+1) m:ℂ)*
    ∫ x,(crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianCompanion ρ k m w d a x)*
      (crossoverArcGaussianSpatialError ρ k m d w a x*ψ (crossoverArcPhysicalBackgroundPathPair k m x).2.1)
      ∂ν.prod ν

theorem crossoverArcIntervalGaussianMomentPathTest_eq_occupation_add_error (hl : 3≤l+1)
    {ρ : ℝ} (hρ : ρ≤Real.pi) (k : ℕ) (w : ℂ) (d : unitInterval) (a : J→ℂ)
    (ψ : P→ℂ) (hψ : Measurable ψ) (hBound : ∀ f,‖ψ f‖≤1) :
    let ν := crossoverGaussianBlockLaw (l+1)
    let U (m : ℤ) (x : Ω) := crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianCompanion ρ k m w d a x
    let Z m := crossoverArcGaussianSpatialError ρ k m d w a
    let E := Complex.exp (((d:ℝ)*‖w‖^2:ℝ):ℂ)
    (∀ m, Integrable (U m) (ν.prod ν)) → (∀ m x,‖Z m x‖≤1) →
    crossoverArcIntervalGaussianMomentPathTest ρ k w d a ψ =
      E*crossoverArcPhysicalCompanionWindingMomentWeighted (ψ ∘ Prod.fst) ρ k w d a+
        crossoverArcIntervalWindingPathTestError ρ k w d a ψ := by
  intro ν U Z E hi hz
  let v (m : ℤ) := (crossoverRankOneReferenceWindingWeight 0 ((k+1:ℕ):ℝ) (l+1) m:ℂ)
  let V := crossoverRankOneAdmissibleWindings (l+1)
  let M m := crossoverArcCutGaussianSpatialWeight ρ k m d w a
  let W := (k+1:ℝ)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let β i := ε*a i
  let g (i : J) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let T := crossoverRankOneFreeReferenceCoordinates (l:=l) 0 W
  let S m := crossoverRankOneRegularChartReference (l:=l) ρ k 0 m
  let Ψ (m : ℤ) (x : Ω) := ψ (crossoverArcPhysicalBackgroundPathPair k m x).2.1
  have hΨ m : Measurable (Ψ m) := hψ.comp (measurable_crossoverArcPhysicalBackgroundPathPair hl k m).snd.fst
  have hOff (m : ℤ) (x : Ω) (hx : x∉S m) : U m x=0 := by
    change (S m).indicator _ x*_=0
    rw [indicator_of_notMem hx,zero_mul]
  have hFar (m : ℤ) (hm : m∉V) (x : Ω) : U m x=0 := by
    apply hOff
    intro hx
    let y (i : J) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
    apply hm (mem_crossoverRankOneAdmissibleWindings y m (sum_crossoverRankOneReferenceIncrement_winding _ _ _ _) ?_)
    intro i
    have hb : |crossoverRankOneScalarReference 0 W x.1 i|+|y i|≤ρ := by
      simpa only [W,y,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Nat.cast_add_one] using hx i
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb.trans hρ)
  have hU (m : ℤ) : Integrable (fun x ↦ Ψ m x*U m x) (ν.prod ν) := by
    apply (hi m).norm.mono' ((hΨ m).aestronglyMeasurable.mul (hi m).aestronglyMeasurable)
    exact ae_of_all _ fun x ↦ by
      change ‖Ψ m x*U m x‖≤‖U m x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hBound _)
  have hIZ m : Integrable (fun x ↦ U m x*(Z m x*Ψ m x)) (ν.prod ν) := by
    have hZ := (measurable_crossoverArcGaussianSpatialError hl ρ k m d w a).mul (hΨ m)
    apply (hi m).norm.mono' ((hi m).aestronglyMeasurable.mul hZ.aestronglyMeasurable)
    exact ae_of_all _ fun x ↦ by
      change ‖U m x*(Z m x*Ψ m x)‖≤‖U m x‖
      have hSmall : ‖Z m x*Ψ m x‖≤1 := by
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hz m x) (hBound _)
          (norm_nonneg (Ψ m x)) (show (0:ℝ)≤1 from zero_le_one)
      exact (norm_mul (U m x) (Z m x*Ψ m x)).trans_le
        (mul_le_of_le_one_right (norm_nonneg _) hSmall)
  have hSplit (m : ℤ) (x : Ω) : U m x*M m x*Ψ m x=
      E*(Ψ m x*U m x)+U m x*(Z m x*Ψ m x) := by
    by_cases h : x∈S m
    · change U m x*M m x*Ψ m x=E*(Ψ m x*U m x)+U m x*((M m x-(S m).indicator (fun _ ↦ E) x)*Ψ m x)
      rw [indicator_of_mem h]
      ring
    · simp only [hOff m x h,zero_mul,mul_zero,add_zero]
  have hTest (m : ℤ) (x : Ω) :
      crossoverArcRegularSpatialTest ρ k m β g (ε*w) (crossoverArcIntervalGauge d a w)
        (crossoverArcPinnedLogPathTest ψ m) (T x)=
      crossoverArcRegularSpatialTest ρ k m β g (ε*w) (crossoverArcIntervalGauge d a w) (fun _ ↦ 1) (T x)*Ψ m x := by
    unfold crossoverArcRegularSpatialTest
    by_cases hx : T x∈crossoverRankOneFreeRegularChart ρ m
    · simp only [indicator_of_mem hx,mul_one]
      rw [crossoverArcPinnedLogPathTest_reference ψ k m x]
    · simp only [indicator_of_notMem hx,zero_mul]
  have hSec (m : ℤ) : (∫ x,crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
      crossoverArcRegularSpatialTest ρ k m β g (ε*w) (crossoverArcIntervalGauge d a w)
        (crossoverArcPinnedLogPathTest ψ m) (T x) ∂ν.prod ν)=
      E*(∫ x,Ψ m x*U m x ∂ν.prod ν)+∫ x,U m x*(Z m x*Ψ m x) ∂ν.prod ν := by
    have he (x : Ω) := (crossoverArcGaussianSector_interval_eq ρ k m d w a x)
    calc
      _ = ∫ x,E*(Ψ m x*U m x)+U m x*(Z m x*Ψ m x) ∂ν.prod ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun x ↦ by
          change crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
            crossoverArcRegularSpatialTest ρ k m β g (ε*w) (crossoverArcIntervalGauge d a w)
              (crossoverArcPinnedLogPathTest ψ m) (T x)=_
          rw [hTest m x,← mul_assoc,he x,hSplit]
      _ = _ := by rw [integral_add ((hU m).const_mul E) (hIZ m),integral_const_mul]
  have hA : crossoverArcPhysicalCompanionWindingMomentWeighted (ψ ∘ Prod.fst) ρ k w d a=
      ∑ m∈V,v m*∫ x,Ψ m x*U m x ∂ν.prod ν := by
    apply tsum_eq_sum
    intro m hm
    change v m*(∫ x,Ψ m x*U m x ∂ν.prod ν)=0
    simp [hFar m hm]
  have hErr : crossoverArcIntervalWindingPathTestError ρ k w d a ψ=
      ∑ m∈V,v m*∫ x,U m x*(Z m x*Ψ m x) ∂ν.prod ν := by
    apply tsum_eq_sum
    intro m hm
    change v m*(∫ x,U m x*(Z m x*Ψ m x) ∂ν.prod ν)=0
    simp [hFar m hm]
  rw [hA,hErr,Finset.mul_sum,← Finset.sum_add_distrib]
  unfold crossoverArcIntervalGaussianMomentPathTest crossoverArcPhysicalGaussianWindingSum
  dsimp only
  apply Finset.sum_congr rfl
  intro m _
  rw [hSec]
  simp only [v,Nat.cast_add_one]
  ring

end NHBandPoisson
