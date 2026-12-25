module

public import NHBandPoisson.CrossoverArcMarkedPhysicalWindingMoment
public import NHBandPoisson.CrossoverArcGaugedPathTest

/-! At zero field the spatial likelihood correction does not depend
on the output mark. This separates its error from the cofactor limit. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J→ℝ) × (J→ℝ)
local notation "P" => C(unitInterval,ℝ)

theorem crossoverArcGaussianSector_marked_zero_eq (ρ : ℝ) (k : ℕ) (m : ℤ)
    (a g : J→ℂ) (x : Ω) :
    let W := (k+1:ℝ)
    let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
    let β i := ε*a i
    let T := crossoverRankOneFreeReferenceCoordinates (l:=l) 0 W
    crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
      crossoverArcRegularSpatialTest ρ k m β g 0 0 (fun _ ↦ 1) (T x)=
      (crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianMarkedCompanion ρ k m 0 a g x)*
        crossoverArcCutGaussianSpatialWeight ρ k m 0 0 a x := by
  intro W ε β T
  let π := crossoverArcGaussianCompanionCoordinates (l:=l) W
  let b := crossoverRankOneScalarReference 0 W x.1
  let y (i : J) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  have hb : crossoverRankOneFreeArray (T x).1=b := crossoverRankOneFreeArray_reference_eq _ _ _
  have hy : crossoverRankOneFreeAngularArray m (T x)=y := by
    unfold crossoverRankOneFreeAngularArray y
    rw [show crossoverRankOneFreeArray (T x).2=crossoverRankOneScalarReference 0 W x.2 from crossoverRankOneFreeArray_reference_eq _ _ _]
  let S := crossoverRankOneRegularChartReference (l:=l) ρ k 0 m
  have hS : x∈S ↔ ∀ i,|b i|+|y i|≤ρ := by
    simp only [S,crossoverRankOneRegularChartReference,b,y,W,mem_ofPred_eq,norm_zero,
      zero_pow (by decide : (2:ℕ)≠0),Nat.cast_add_one]
  have he₁ : T x∈crossoverRankOneFreeRegularChart ρ m ↔ x∈S := by
    change (∀ i,|crossoverRankOneFreeArray (T x).1 i|+|crossoverRankOneFreeAngularArray m (T x) i|≤ρ) ↔ _
    rw [hb,hy,hS]
  have he₂ : π x∈crossoverArcCenterRegularReferenceChart W m ρ ↔ x∈S := hS.symm
  simp only [crossoverArcRegularSpatialTest,crossoverArcCutPhysicalBackground,
    crossoverArcCutGaussianMarkedCompanion,crossoverArcCenterMarkedRegularReferenceValue,
    crossoverArcCutGaussianSpatialWeight,crossoverArcCenterSpatialWeight]
  by_cases h : x∈S
  · rw [indicator_of_mem (he₁.mpr h),indicator_of_mem h,
      indicator_of_mem (he₂.mpr h),indicator_of_mem (he₂.mpr h),hb,hy]
    have hM (s : Finset J) :
        crossoverArcGaugedSpatialMultiplier k s a ε 0 b y=
          crossoverArcPhysicalSpatialMultiplier k β g 0
            (crossoverArcSpatialBlockPinAction (k+1) β (crossoverArcPhysicalMassShares b)) b y := by
      have hr : crossoverArcCompanionRadialMean k β (fun i ↦ if i∈s then 1 else 0) 0 y=
          crossoverArcCompanionRadialMean k β g 0 y := by
        funext i
        simp [crossoverArcCompanionRadialMean,crossoverArcCompanionRadialMoment]
      unfold crossoverArcGaugedSpatialMultiplier crossoverArcPhysicalSpatialMultiplier
      simp only [mul_zero,zero_mul,Complex.zero_re,add_zero,β] at hr ⊢
      rw [hr]
      simp only [crossoverArcCompanionRadialMoment,mul_zero,zero_mul,add_zero]
    change
      crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
        (crossoverArcPhysicalSpatialMultiplier k β g 0 _
          b y*crossoverArcCenteredCompanionReadout b y β g 0
            (crossoverArcCompanionRadialMean k β g 0 y)*1)=
      (crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
        crossoverArcCenterMarkedReferenceValue k W 0 m a g (π x))*
        crossoverArcGaugedSpatialMultiplier k (crossoverArcDiscreteInterval l 0) a ε 0 b y
    rw [hM]
    have he : crossoverArcCenterMarkedReferenceValue k W 0 m a g (π x)=
        crossoverArcCenteredCompanionReadout b y β g 0 (crossoverArcCompanionRadialMean k β g 0 y) := by
      simp only [crossoverArcCenterMarkedReferenceValue,π,crossoverArcGaussianCompanionCoordinates,β,b,y,ε,mul_zero]
    rw [he]
    simp only [Complex.zero_re,mul_zero,sub_zero,mul_one]
    ac_rfl
  · rw [indicator_of_notMem (mt he₁.mp h),indicator_of_notMem h,
      indicator_of_notMem (mt he₂.mp h),indicator_of_notMem (mt he₂.mp h)]
    simp

def crossoverArcMarkedGaussianMomentPathTest (ρ : ℝ) (k : ℕ) (η : ℝ→ℂ)
    (a : J→ℂ) (ψ : P→ℂ) : ℂ :=
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*(k+1:ℝ)))⁻¹:ℝ)
  crossoverArcPhysicalGaussianWindingSum ρ k (fun i ↦ ε*a i)
    (fun i ↦ η (quadraticRingSiteTime i)) 0 0
    (crossoverArcPinnedLogPathTest ψ)

def crossoverArcMarkedWindingPathTestError (ρ : ℝ) (k : ℕ) (η : ℝ→ℂ)
    (a : J→ℂ) (ψ : P→ℂ) : ℂ :=
  let ν := crossoverGaussianBlockLaw (l+1)
  ∑' m : ℤ,(crossoverRankOneReferenceWindingWeight 0 ((k+1:ℕ):ℝ) (l+1) m:ℂ)*
    ∫ x,(crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianMarkedCompanion ρ k m 0 a (fun i ↦ η (quadraticRingSiteTime i)) x)*
      (crossoverArcGaussianSpatialError ρ k m 0 0 a x*ψ (crossoverArcPhysicalBackgroundPathPair k m x).2.1)
      ∂ν.prod ν

theorem crossoverArcMarkedGaussianMomentPathTest_eq_occupation_add_error (hl : 3≤l+1)
    {ρ : ℝ} (hρ : ρ≤Real.pi) (k : ℕ) (η : ℝ→ℂ) (a : J→ℂ)
    (ψ : P→ℂ) (hψ : Measurable ψ) (hBound : ∀ f,‖ψ f‖≤1) :
    let ν := crossoverGaussianBlockLaw (l+1)
    let U (m : ℤ) (x : Ω) := crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianMarkedCompanion ρ k m 0 a (fun i ↦ η (quadraticRingSiteTime i)) x
    let Z m := crossoverArcGaussianSpatialError ρ k m 0 0 a
    (∀ m, Integrable (U m) (ν.prod ν)) → (∀ m x,‖Z m x‖≤1) →
    crossoverArcMarkedGaussianMomentPathTest ρ k η a ψ =
      crossoverArcPhysicalMarkedCompanionWindingMoment η (ψ ∘ Prod.fst) ρ k a+
        crossoverArcMarkedWindingPathTestError ρ k η a ψ := by
  intro ν U Z hi hz
  let E : ℂ := 1
  let v (m : ℤ) := (crossoverRankOneReferenceWindingWeight 0 ((k+1:ℕ):ℝ) (l+1) m:ℂ)
  let V := crossoverRankOneAdmissibleWindings (l+1)
  let M m := crossoverArcCutGaussianSpatialWeight ρ k m 0 0 a
  let W := (k+1:ℝ)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let β i := ε*a i
  let g (i : J) := η (quadraticRingSiteTime i)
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
    have hZ := (measurable_crossoverArcGaussianSpatialError hl ρ k m 0 0 a).mul (hΨ m)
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
    · have hZ : Z m x=M m x-(S m).indicator (fun _ ↦ E) x := by
        simp [Z,M,E,S,crossoverArcGaussianSpatialError]
      rw [hZ,indicator_of_mem h]
      ring
    · simp only [hOff m x h,zero_mul,mul_zero,add_zero]
  have hTest (m : ℤ) (x : Ω) :
      crossoverArcRegularSpatialTest ρ k m β g 0 0
        (crossoverArcPinnedLogPathTest ψ m) (T x)=
      crossoverArcRegularSpatialTest ρ k m β g 0 0 (fun _ ↦ 1) (T x)*Ψ m x := by
    unfold crossoverArcRegularSpatialTest
    by_cases hx : T x∈crossoverRankOneFreeRegularChart ρ m
    · simp only [indicator_of_mem hx,mul_one]
      rw [crossoverArcPinnedLogPathTest_reference ψ k m x]
    · simp only [indicator_of_notMem hx,zero_mul]
  have hSec (m : ℤ) : (∫ x,crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
      crossoverArcRegularSpatialTest ρ k m β g 0 0
        (crossoverArcPinnedLogPathTest ψ m) (T x) ∂ν.prod ν)=
      E*(∫ x,Ψ m x*U m x ∂ν.prod ν)+∫ x,U m x*(Z m x*Ψ m x) ∂ν.prod ν := by
    have he (x : Ω) := (crossoverArcGaussianSector_marked_zero_eq ρ k m a g x)
    calc
      _ = ∫ x,E*(Ψ m x*U m x)+U m x*(Z m x*Ψ m x) ∂ν.prod ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun x ↦ by
          change crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
            crossoverArcRegularSpatialTest ρ k m β g 0 0
              (crossoverArcPinnedLogPathTest ψ m) (T x)=_
          rw [hTest m x,← mul_assoc,he x,hSplit]
      _ = _ := by rw [integral_add ((hU m).const_mul E) (hIZ m),integral_const_mul]
  have hA : crossoverArcPhysicalMarkedCompanionWindingMoment η (ψ ∘ Prod.fst) ρ k a=
      ∑ m∈V,v m*∫ x,Ψ m x*U m x ∂ν.prod ν := by
    apply tsum_eq_sum
    intro m hm
    change v m*(∫ x,Ψ m x*U m x ∂ν.prod ν)=0
    simp [hFar m hm]
  have hErr : crossoverArcMarkedWindingPathTestError ρ k η a ψ=
      ∑ m∈V,v m*∫ x,U m x*(Z m x*Ψ m x) ∂ν.prod ν := by
    apply tsum_eq_sum
    intro m hm
    change v m*(∫ x,U m x*(Z m x*Ψ m x) ∂ν.prod ν)=0
    simp [hFar m hm]
  rw [hA,hErr,← Finset.sum_add_distrib]
  unfold crossoverArcMarkedGaussianMomentPathTest crossoverArcPhysicalGaussianWindingSum
  dsimp only
  apply Finset.sum_congr rfl
  intro m _
  rw [hSec]
  simp only [v,Nat.cast_add_one,E,one_mul]
  ring

end NHBandPoisson
