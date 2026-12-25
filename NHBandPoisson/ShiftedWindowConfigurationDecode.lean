module

public import NHBandPoisson.PlanarVagueWeightedShift
public import NHBandPoisson.UnitPoissonWindowImages

/-! Separated translations encode a tuple of bounded-window
configurations in one measure with a continuous decoder. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal CompactlySupported BigOperators

namespace NHBandPoisson

def shiftedRadiusCutoff (K : ℕ) (a : ℂ) : PlanarLaplaceTest :=
  ⟨⟨⟨fun z ↦ planarRadiusCutoff K (z-a),
        (planarRadiusCutoff K).continuous.comp (continuous_id.sub continuous_const)⟩,
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a ((K:ℝ)+1))
        (fun z h ↦ by
          by_contra hOut
          exact h (planarRadiusCutoffValue_eq_zero K (by
            simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hOut)))⟩,
    fun z ↦ (planarRadiusCutoffValue_bounds K (z-a)).1⟩

variable {I : Type*} [Fintype I]

/-- Equally spaced real translations embedded in the plane. -/
def windowFamilyShift (K : ℕ) (i : I) : ℂ :=
  Complex.ofReal (3*((K:ℝ)+1)*((Fintype.equivFin I i).val:ℝ))

theorem windowFamilyShift_separation (K : ℕ) {i j : I} (h : i ≠ j) :
    3*((K:ℝ)+1) ≤ ‖windowFamilyShift K j-windowFamilyShift K i‖ := by
  let e := Fintype.equivFin I
  have hne : (e j).val ≠ (e i).val := fun hv ↦ h (e.injective (Fin.ext hv)).symm
  have hNat : 1 ≤ |((e j).val:ℝ)-((e i).val:ℝ)| := by
    rcases lt_or_gt_of_ne hne with hj | hi
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hj.le))]
      have hcast : ((e j).val:ℝ)+1 ≤ ((e i).val:ℝ) := by exact_mod_cast hj
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hi.le))]
      have hcast : ((e i).val:ℝ)+1 ≤ ((e j).val:ℝ) := by exact_mod_cast hi
      linarith
  have hK : 0 ≤ 3*((K:ℝ)+1) := by positivity
  change _ ≤ ‖Complex.ofReal (3*((K:ℝ)+1)*((e j).val:ℝ))-
    Complex.ofReal (3*((K:ℝ)+1)*((e i).val:ℝ))‖
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hK]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hNat hK

def decodeShiftedWindowFamily (K : ℕ) (p : PlanarVagueMeasure) (i : I) : PlanarVagueMeasure :=
  p.weightedShift (shiftedRadiusCutoff K (windowFamilyShift K i)) (windowFamilyShift K i)

theorem continuous_decodeShiftedWindowFamily (K : ℕ) :
    Continuous (decodeShiftedWindowFamily (I:=I) K) :=
  continuous_pi fun _ ↦ PlanarVagueMeasure.continuous_weightedShift _ _

theorem decodeShiftedWindowFamily_measure
    (K : ℕ) {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBK : ∀ i,B i ⊆ closedBall (0:ℂ) (K:ℝ)) {encoded : PlanarVagueMeasure} {μ : Measure ℂ}
    (hEncoded : encoded.measure = ∑ j,((μ.restrict (B j)).map (fun z ↦ z+windowFamilyShift K j))) (i : I) :
    (decodeShiftedWindowFamily K encoded i).measure = μ.restrict (B i) := by
  classical
  let χ (z : ℂ) := ENNReal.ofReal (planarRadiusCutoffValue K (z-windowFamilyShift K i))
  have hχ : Measurable χ :=
    ENNReal.measurable_ofReal.comp (shiftedRadiusCutoff K (windowFamilyShift K i)).val.continuous.measurable
  have hOne (z : ℂ) (hz : z∈B i) : χ (z+windowFamilyShift K i) = 1 := by
    simp only [χ,add_sub_cancel_right,planarRadiusCutoffValue_eq_one K (hBK i hz),ENNReal.ofReal_one]
  have hZero (j : I) (hji : j ≠ i) (z : ℂ) (hz : z∈B j) :
      χ (z+windowFamilyShift K j) = 0 := by
    let a := windowFamilyShift K i
    let b := windowFamilyShift K j
    have hSep : 3*((K:ℝ)+1) ≤ ‖b-a‖ := windowFamilyShift_separation K hji.symm
    have hzK : ‖z‖ ≤ (K:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hBK j hz
    have hTri : ‖b-a‖ ≤ ‖z+b-a‖+‖z‖ := by
      have ht := norm_sub_le (z+b-a) z
      rwa [show z+b-a-z=b-a by abel] at ht
    have hOut : z+b-a ∉ closedBall (0:ℂ) ((K:ℝ)+1) := by
      rw [mem_closedBall, dist_zero_right]
      intro hn
      have : (0:ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    exact (congrArg ENNReal.ofReal (planarRadiusCutoffValue_eq_zero K hOut)).trans ENNReal.ofReal_zero
  change ((encoded.measure.withDensity χ).map (fun z ↦ z-windowFamilyShift K i)) = _
  rw [hEncoded, ← Measure.sum_fintype, withDensity_sum, Measure.sum_fintype,
    Finset.sum_eq_single i]
  · exact PlanarVagueMeasure.withDensity_map_add_eq_of_weight_one (hB i) _ hχ hOne
  · exact fun j _ hji ↦
      PlanarVagueMeasure.withDensity_map_add_eq_zero_of_weight_zero (hB j) _ hχ (hZero j hji)
  · simp

end NHBandPoisson
