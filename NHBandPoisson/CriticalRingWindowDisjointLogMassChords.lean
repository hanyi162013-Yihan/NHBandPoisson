module

public import NHBandPoisson.CriticalRingWindowArcLogMassChordVector
public import NHBandPoisson.CriticalRingClippedProfileLogMassChord
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Disjoint growing arcs have independent Gaussian log-mass
fluctuations, even when their positions and separation vary. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology ProbabilityTheory

namespace NHBandPoisson

theorem disjoint_ringArcBonds_of_separation {L : ℕ} [NeZero L]
    (i j b : Fin L) (hNear : b.val ≤ j.val) (hFar : b.val ≤ L-j.val) :
    Disjoint (ringArcBonds i b) (ringArcBonds (i+j) b) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  have hX : (x-i).val < b.val := by
    simpa only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def] using
      (mem_ringArcBonds_iff i b x).mp hx
  have hY : (x-(i+j)).val < b.val := by
    simpa only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def] using
      (mem_ringArcBonds_iff (i+j) b x).mp hy
  have hEq : x-i = (x-(i+j))+j := by abel
  have hB : (x-(i+j)).val+j.val < L := by omega
  rw [hEq] at hX
  change ((x-(i+j)).val+j.val)%L < b.val at hX
  rw [Nat.mod_eq_of_lt hB] at hX
  omega

def mesoscopicLogChordPairCoordinates (x : EuclideanSpace ℝ Bool) : ℝ × ℝ := (x false,x true)

theorem continuous_mesoscopicLogChordPairCoordinates : Continuous mesoscopicLogChordPairCoordinates :=
  (EuclideanSpace.proj false).continuous.prodMk (EuclideanSpace.proj true).continuous

theorem map_mesoscopicLogChordPairCoordinates_gaussian :
    (centeredMultivariateGaussianProbability ((3/2:ℝ) • (1:Matrix Bool Bool ℝ))).map
      mesoscopicLogChordPairCoordinates =
    nearOriginRingMesoscopicGaussianProbability.prod nearOriginRingMesoscopicGaussianProbability := by
  let A := (3/2:ℝ) • (1:Matrix Bool Bool ℝ)
  let μ := multivariateGaussian (0:EuclideanSpace ℝ Bool) A
  have hA : A.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  let L := (EuclideanSpace.proj (𝕜 := ℝ) false).prod (EuclideanSpace.proj true)
  have hLaw : HasGaussianLaw mesoscopicLogChordPairCoordinates μ := IsGaussian.hasGaussianLaw_id.map_fun L
  have hI : IndepFun (fun y : EuclideanSpace ℝ Bool ↦ y false) (fun y ↦ y true) μ :=
    HasGaussianLaw.indepFun_of_covariance_eq_zero hLaw (by
      rw [covariance_eval_multivariateGaussian hA]
      simp [A])
  have h₀ := measurePreserving_eval_multivariateGaussian (μ := (0:EuclideanSpace ℝ Bool)) hA (i := false)
  have h₁ := measurePreserving_eval_multivariateGaussian (μ := (0:EuclideanSpace ℝ Bool)) hA (i := true)
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (fun y ↦ (y false,y true)) =
    (gaussianReal 0 (3/2:ℝ).toNNReal).prod (gaussianReal 0 (3/2:ℝ).toNNReal)
  rw [hI.map_prod_eq_prod_map_map h₀.measurable.aemeasurable h₁.measurable.aemeasurable,h₀.map_eq,h₁.map_eq]
  simp [A]

set_option maxHeartbeats 11100000 in
theorem tendsto_ringWindowPhysicalScaledDisjointLogMassChords_near_origin
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool)
    (b i j : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hArc : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (hDisjoint : ∀ᶠ n in atTop, Disjoint (ringArcBonds (i n) (b n)) (ringArcBonds (j n) (b n))) :
    Tendsto (fun n ↦ (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
      (fun x ↦ (ringScaledLogMassChord ((m n+2:ℕ):ℝ) (i n) (b n) x,
        ringScaledLogMassChord ((m n+2:ℕ):ℝ) (j n) (b n) x))) atTop
      (𝓝 (nearOriginRingMesoscopicGaussianProbability.prod nearOriginRingMesoscopicGaussianProbability)) := by
  let s (n : ℕ) (a : Bool) := if a then j n else i n
  let T : Matrix Bool Bool ℝ := 1
  have hO (a d : Bool) : Tendsto (fun n ↦
      ((ringArcBonds (s n a) (b n) ∩ ringArcBonds (s n d) (b n)).card:ℝ)/((b n).val:ℝ))
      atTop (𝓝 (T a d)) := by
    by_cases hEq : a = d
    · subst d
      rw [show T a a = 1 from Matrix.one_apply_eq _]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      simp only [Finset.inter_self,card_ringArcBonds]
      exact (div_self (Nat.cast_pos.mpr (hb n)).ne').symm
    · rw [show T a d = 0 from Matrix.one_apply_ne hEq]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hDisjoint] with n hn
      have hd : Disjoint (ringArcBonds (s n a) (b n)) (ringArcBonds (s n d) (b n)) := by
        cases a <;> cases d <;> simp_all [s,Disjoint.symm]
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty,Nat.cast_zero,zero_div]
  have hTime (a : Bool) : Tendsto (fun n ↦ ((b n).val:ℝ)/((b n).val:ℝ)) atTop (𝓝 ((fun _ : Bool ↦ (1:ℝ)) a)) :=
    tendsto_const_nhds.congr fun n ↦ (div_self (Nat.cast_pos.mpr (hb n)).ne').symm
  have h := (tendsto_ringWindowPhysicalScaledArcLogMassChordVector_near_origin
    m k hk hWidth hA₀ hA hLower hUpper r hr hRadius U hU hSub hCount left
    (fun n ↦ (b n).val) hb hArc hRate s (fun n _ ↦ b n) (fun n _ ↦ hb n) (fun _ _ ↦ le_rfl)
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hTime T hO).2
  have hS : normalizedMesoscopicArcCovariance (fun _ : Bool ↦ 1) T = (3/2:ℝ) • (1:Matrix Bool Bool ℝ) := by
    ext a d
    simp [normalizedMesoscopicArcCovariance,T]
  rw [hS] at h
  have hMap := (ProbabilityMeasure.continuous_map continuous_mesoscopicLogChordPairCoordinates).continuousAt.tendsto.comp h
  rw [map_mesoscopicLogChordPairCoordinates_gaussian] at hMap
  refine hMap.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  let P := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) : Measure (Fin (k n+1) → ℝ))
  change (P.map (ringPhysicalScaledArcLogMassChordVector ((m n+2:ℕ):ℝ) (s n) (fun _ ↦ b n))).map
    mesoscopicLogChordPairCoordinates = P.map _
  rw [Measure.map_map continuous_mesoscopicLogChordPairCoordinates.measurable
    (measurable_ringPhysicalScaledArcLogMassChordVector _ _ _)]
  rfl

end NHBandPoisson
