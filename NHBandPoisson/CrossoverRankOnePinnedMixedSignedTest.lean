module

public import NHBandPoisson.CrossoverRankOneMixedSignedRadial
public import NHBandPoisson.CrossoverPinnedRankOneMixedDefect
public import NHBandPoisson.CrossoverRankOnePinnedRegularIntegral
public import NHBandPoisson.CrossoverRankOnePhysicalMixedFree

/-! The signed mixed radial integral in pinned coordinates agrees
with the regular density and is bounded on every damaged sector. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l→ℝ×ℝ
local notation "F" => (Fin l→ℝ)×(Fin l→ℝ)
local notation "Prev" => Equiv.symm (finRotate (l+1))

theorem crossoverPinnedRankOnePositive_eq_free (m : ℤ) (v : V) :
    crossoverPinnedRankOnePositive m v=crossoverRankOneFreeArray (fun i ↦ (v i).1) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [crossoverPinnedRankOnePositive,crossoverRankOneFreeArray,crossoverPinnedScalarPair,crossoverPinnedLastPair]
  · simp [crossoverPinnedRankOnePositive,crossoverRankOneFreeArray,crossoverPinnedScalarPair]

def crossoverPinnedRankOneMixedSignedTest (m : ℤ) (k : ℕ) (a z : ℂ) (v : V) : ℂ :=
  let b := crossoverPinnedRankOnePositive m v
  let y := crossoverPinnedRankOneAngle m v
  (Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) b):ℂ)*
    crossoverRankOneMixedSignedRadialIntegral k a z (fun i ↦ (v i).1) y

theorem measurable_crossoverPinnedRankOneMixedSignedTest (hl : 3≤l+1) (m : ℤ) (k : ℕ) (a z : ℂ) :
    Measurable (crossoverPinnedRankOneMixedSignedTest (l:=l) m k a z) := by
  have hb := (continuous_crossoverPinnedRankOnePositive (l:=l) m).measurable
  have hy := (continuous_crossoverPinnedRankOneAngle (l:=l) m).measurable
  have hx : Measurable (fun v : V ↦ fun i : Fin l ↦ (v i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hE := (continuous_periodicEnergy (‖a‖^2) (l+1)).measurable.comp hb
  have hF := Complex.continuous_ofReal.measurable.comp (hE.const_mul (-(k+1:ℝ))).exp
  exact hF.mul (measurable_crossoverRankOneMixedSignedRadialIntegral hl k a z hx hy)

theorem ofReal_norm_crossoverPinnedRankOneMixedSignedTest_le_defectDensity
    (m : ℤ) (k : ℕ) (a z : ℂ) {ε : ℝ} (D : Finset J)
    (hRad : ∀ p x : ℝ, |p|+|x|≤2*ε → crossoverRankOneRadialMoment k 0 (k+1:ℝ)
      ((‖z‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor p x)≠0)
    {v : V} (hv : v∈crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε D) :
    ENNReal.ofReal ‖crossoverPinnedRankOneMixedSignedTest m k a z v‖ ≤
      crossoverPinnedRankOneMixedDefectDensity ε D k a z m
        (fun u ↦ (crossoverPinnedPhysicalRadialChart m u).siteComplement) v := by
  let b := crossoverPinnedRankOnePositive m v
  let y := crossoverPinnedRankOneAngle m v
  let x (i : Fin l) := (v i).1
  let Q := (crossoverPinnedPhysicalRadialChart m v).siteComplement
  let E := insert (Fin.last l) D
  have hy : (∑ i,y i)=2*Real.pi*(m:ℝ) := sum_crossoverPinnedScalarPair_snd _ _
  have hb : b=crossoverRankOneFreeArray x := crossoverPinnedRankOnePositive_eq_free m v
  have hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
    ginibreCycleNormalColumns l)∈Matrix.unitaryGroup _ ℂ :=
    (crossoverPinnedPhysicalRadialChart m v).siteCompletion
  have hI := crossoverRankOneMixedSignedRadialIntegral_eq_integral k a z x y m hy Q (hb ▸ hQ)
  rw [← hb] at hI
  have h₀ (i : J) (hi : i∈crossoverRegularScalarEdges E) :
      crossoverRankOneRadialMoment k 0 (k+1:ℝ) ((‖z‖^2:ℝ):ℂ)
        (crossoverRankOneAngularFactor (y (Prev i)) (y i))≠0 := by
    obtain ⟨hp,hq⟩ := (Finset.mem_filter.mp hi).2
    have hp' : Prev i∉D := fun h ↦ hp (Finset.mem_insert_of_mem h)
    have hq' : i∉D := fun h ↦ hq (Finset.mem_insert_of_mem h)
    have hP : |y (Prev i)|≤ε := (hv.1 (Prev i) hp').2
    have hY : |y i|≤ε := (hv.1 i hq').2
    exact hRad _ _ (by linarith only [hP,hY])
  unfold crossoverPinnedRankOneMixedDefectDensity
  rw [indicator_of_mem hv]
  let e := Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) b)
  change ENNReal.ofReal ‖(e:ℂ)*crossoverRankOneMixedSignedRadialIntegral k a z x y‖ ≤
    crossoverRankOneMixedSpecialDefectDensity E k a z b y Q
  rw [hI,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤e from Real.exp_nonneg _),
    ENNReal.ofReal_mul (show 0≤e from Real.exp_nonneg _)]
  unfold crossoverRankOneMixedSpecialDefectDensity
  dsimp only
  rw [sum_crossoverScalarFrameStepEnergy]
  exact mul_le_mul' le_rfl (ofReal_norm_integral_crossoverRankOnePhysicalMixedRadialIntegrand_le E k a z b y Q h₀)

set_option maxHeartbeats 2000000 in
theorem crossoverPinnedRankOneMixedRegular_eq_free
    (m : ℤ) (k : ℕ) (a z : ℂ) (ρ : ℝ) (x : F)
    (hRad : ∀ p y : ℝ, |p|+|y|≤2*ρ → crossoverRankOneRadialMoment k 0 (k+1:ℝ)
      ((‖z‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor p y)≠0) :
    let v := crossoverRankOnePinnedCoordinates m x
    let Q := (crossoverPinnedPhysicalRadialChart m v).siteComplement
    (crossoverPinnedRankOneRegularChart m ρ).indicator (crossoverPinnedRankOneMixedSignedTest m k a z) v =
      crossoverRankOnePhysicalMixedFreeDeterminant ρ k a z m Q x := by
  intro v Q
  let b := crossoverRankOneFreeArray x.1
  let y := crossoverRankOneFreeAngularArray m x
  have hb := crossoverRankOnePinnedCoordinates_positive m x
  have hy := crossoverRankOnePinnedCoordinates_angle m x
  have hSum : (∑ i,y i)=2*Real.pi*(m:ℝ) := by
    unfold y
    rw [← hy]
    exact sum_crossoverPinnedScalarPair_snd _ _
  have hQ := (crossoverPinnedPhysicalRadialChart m v).siteCompletion
  change Matrix.fromCols Q (ginibreCycleFrameAdjoint l
    (crossoverRankOnePhysicalFrame (crossoverPinnedRankOnePositive m v))*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup _ ℂ at hQ
  rw [hb] at hQ
  have hx : (fun i : Fin l ↦ (v i).1)=x.1 := rfl
  have hChart : v∈crossoverPinnedRankOneRegularChart m ρ ↔ x∈crossoverRankOneFreeRegularChart ρ m := by
    unfold crossoverPinnedRankOneRegularChart crossoverRankOneFreeRegularChart
    simp only [mem_setOf_eq,v,hb,hy]
  unfold crossoverRankOnePhysicalMixedFreeDeterminant
  by_cases h : x∈crossoverRankOneFreeRegularChart ρ m
  · have h₀ (i : J) : crossoverRankOneRadialMoment k 0 (k+1:ℝ) ((‖z‖^2:ℝ):ℂ)
        (crossoverRankOneAngularFactor (y (Prev i)) (y i))≠0 := by
      have hY (j : J) : |y j|≤ρ := (le_add_of_nonneg_left (abs_nonneg _)).trans (h j)
      exact hRad _ _ (by linarith only [hY (Prev i),hY i])
    let G := crossoverRankOneOrdinaryRadialProduct k (‖z‖^2) y
    let M := crossoverRankOneFiniteRegularMean k z y
    let W := (k+1:ℝ)
    let E : ℂ := Real.exp (-W*periodicEnergy (‖a‖^2) b)
    have hW : 0<W := by unfold W; positivity
    have hMean : (∫ r,crossoverRankOnePhysicalMixedRadialIntegrand k a z b y Q r
        ∂Measure.pi (fun _ : J ↦ expMeasure W)) =
        G*crossoverRankOneMixedSiteDeterminant b y a z Q M := by
      have hI := integral_crossoverRankOneMixedSiteDeterminant_eq_mean b y a z Q k W hW h₀
      have hM (i : J) : M i=
          crossoverRankOneRadialMoment k 1 W ((‖z‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor (y (Prev i)) (y i)) /
            crossoverRankOneRadialMoment k 0 W ((‖z‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor (y (Prev i)) (y i)) := by
        unfold M crossoverRankOneFiniteRegularMean
        dsimp only
        rw [← Complex.sq_norm]
      rw [show M=_ from funext hM]
      simpa only [G,crossoverRankOnePhysicalMixedRadialIntegrand,crossoverRankOneOrdinaryRadialProduct,W] using hI
    have hE : (Real.exp (-((k+1:ℕ):ℝ)*periodicEnergy (‖a‖^2) b):ℂ)=E := by
      rw [Nat.cast_succ]
    rw [indicator_of_mem (hChart.mpr h),indicator_of_mem h]
    unfold crossoverPinnedRankOneMixedSignedTest
    dsimp only
    rw [hb,hy,hx]
    change E*crossoverRankOneMixedSignedRadialIntegral k a z x.1 y =
      (Real.exp (-((k+1:ℕ):ℝ)*periodicEnergy (‖a‖^2) b):ℂ)*G*
        crossoverRankOneMixedSiteDeterminant b y a z Q M
    rw [crossoverRankOneMixedSignedRadialIntegral_eq_integral k a z x.1 y m hSum Q hQ,hMean,hE,mul_assoc]
  · rw [indicator_of_notMem (fun h' ↦ h (hChart.mp h')),indicator_of_notMem h]

end NHBandPoisson
