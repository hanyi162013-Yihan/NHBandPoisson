module

public import NHBandPoisson.CrossoverArcGaussianSpatialError

/-! Exact assembly of the gauged physical integral into its constant
occupation term and the tested spatial error. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J→ℝ) × (J→ℝ)

def crossoverArcIntervalGaussianMoment (ρ : ℝ) (k : ℕ) (w : ℂ) (d : unitInterval) (a : J→ℂ) : ℂ :=
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*(k+1:ℝ)))⁻¹:ℝ)
  crossoverArcPhysicalGaussianWindingSum ρ k (fun i ↦ ε*a i)
    (fun i ↦ crossoverArcIntervalMark d (quadraticRingSiteTime i)) (ε*w) (crossoverArcIntervalGauge d a w) (fun _ _ ↦ 1)

def crossoverArcIntervalWindingError (ρ : ℝ) (k : ℕ) (w : ℂ) (d : unitInterval) (a : J→ℂ) : ℂ :=
  let ν := crossoverGaussianBlockLaw (l+1)
  ∑' m : ℤ,(crossoverRankOneReferenceWindingWeight 0 ((k+1:ℕ):ℝ) (l+1) m:ℂ)*
    ∫ x,(crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianCompanion ρ k m w d a x)*
      crossoverArcGaussianSpatialError ρ k m d w a x ∂ν.prod ν

theorem crossoverArcIntervalGaussianMoment_eq_occupation_add_error (hl : 3≤l+1)
    {ρ : ℝ} (hρ : ρ≤Real.pi) (k : ℕ) (w : ℂ) (d : unitInterval) (a : J→ℂ) :
    let ν := crossoverGaussianBlockLaw (l+1)
    let U (m : ℤ) (x : Ω) := crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianCompanion ρ k m w d a x
    let Z m := crossoverArcGaussianSpatialError ρ k m d w a
    let E := Complex.exp (((d:ℝ)*‖w‖^2:ℝ):ℂ)
    (∀ m, Integrable (U m) (ν.prod ν)) → (∀ m x,‖Z m x‖≤1) →
    crossoverArcIntervalGaussianMoment ρ k w d a=
      E*crossoverArcPhysicalCompanionWindingMoment ρ k w d a+crossoverArcIntervalWindingError ρ k w d a := by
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
  have hIZ m : Integrable (fun x ↦ U m x*Z m x) (ν.prod ν) := by
    apply (hi m).norm.mono' ((hi m).aestronglyMeasurable.mul (measurable_crossoverArcGaussianSpatialError hl ρ k m d w a).aestronglyMeasurable)
    exact ae_of_all _ fun x ↦ (norm_mul _ _).le.trans (mul_le_of_le_one_right (norm_nonneg _) (hz m x))
  have hSplit (m : ℤ) (x : Ω) : U m x*M m x=E*U m x+U m x*Z m x := by
    by_cases h : x∈S m
    · change U m x*M m x=E*U m x+U m x*(M m x-(S m).indicator (fun _ ↦ E) x)
      rw [indicator_of_mem h]
      ring
    · simp only [hOff m x h,zero_mul,mul_zero,add_zero]
  have hSec (m : ℤ) : (∫ x,crossoverArcCenteredCompanionReferenceLikelihood k m (T x)*
      crossoverArcRegularSpatialTest ρ k m β g (ε*w) (crossoverArcIntervalGauge d a w) (fun _ ↦ 1) (T x) ∂ν.prod ν)=
      E*(∫ x,U m x ∂ν.prod ν)+∫ x,U m x*Z m x ∂ν.prod ν := by
    have he x := (crossoverArcGaussianSector_interval_eq ρ k m d w a x).trans (hSplit m x)
    calc
      _ = ∫ x,E*U m x+U m x*Z m x ∂ν.prod ν := integral_congr_ae (ae_of_all _ he)
      _ = _ := by rw [integral_add ((hi m).const_mul E) (hIZ m),integral_const_mul]
  have hA : crossoverArcPhysicalCompanionWindingMoment ρ k w d a=∑ m∈V,v m*∫ x,U m x ∂ν.prod ν := by
    apply tsum_eq_sum
    intro m hm
    change v m*(∫ x,U m x ∂ν.prod ν)=0
    simp [hFar m hm]
  have hErr : crossoverArcIntervalWindingError ρ k w d a=∑ m∈V,v m*∫ x,U m x*Z m x ∂ν.prod ν := by
    apply tsum_eq_sum
    intro m hm
    change v m*(∫ x,U m x*Z m x ∂ν.prod ν)=0
    simp [hFar m hm]
  rw [hA,hErr,Finset.mul_sum,← Finset.sum_add_distrib]
  unfold crossoverArcIntervalGaussianMoment crossoverArcPhysicalGaussianWindingSum
  dsimp only
  apply Finset.sum_congr rfl
  intro m _
  rw [hSec]
  simp only [v,Nat.cast_add_one]
  ring

end NHBandPoisson
