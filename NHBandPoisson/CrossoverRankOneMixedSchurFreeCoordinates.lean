module

public import NHBandPoisson.CrossoverRankOnePinnedMixedSignedTest
public import NHBandPoisson.CrossoverRankOneSchurFreeCoordinates

/-! The mixed integral over the principal chart is the Schur winding
integral in two free increment arrays. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "V" => Fin l→ℝ
local notation "Z" => Fin l→ℝ×ℝ

def crossoverRankOneMixedFreeWindingTest (m : ℤ) (k : ℕ) (a z : ℂ) (x : V) : ℂ :=
  (Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) (crossoverRankOneFreeArray x)):ℂ)*
    ∫ y in crossoverRankOneOpenWindingChart m,
      crossoverRankOneMixedSignedRadialIntegral k a z x (crossoverRankOneRealWindingArray m y)

set_option maxHeartbeats 2000000 in
theorem integrable_integral_crossoverRankOneMixedPrincipal_freeWinding
    (hl : 0<l) (m : ℤ) (k : ℕ) (a z : ℂ)
    (hF : Integrable ((crossoverPinnedRankOnePrincipalChart (l:=l) m).indicator
      (crossoverPinnedRankOneMixedSignedTest m k a z)) volume) :
    Integrable (crossoverRankOneMixedFreeWindingTest (l:=l) m k a z) volume ∧
      (∫ v : Z,(crossoverPinnedRankOnePrincipalChart m).indicator
        (crossoverPinnedRankOneMixedSignedTest m k a z) v)=
        ∫ x : V,crossoverRankOneMixedFreeWindingTest m k a z x := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin l)
  let F := (crossoverPinnedRankOnePrincipalChart (l:=l) m).indicator
    (crossoverPinnedRankOneMixedSignedTest m k a z)
  have hI : Integrable (F ∘ e.symm) (volume : Measure (V×V)) :=
    (he.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hF
  have hInner (x : V) : (∫ y : V,F (e.symm (x,y)))=crossoverRankOneMixedFreeWindingTest m k a z x := by
    unfold crossoverRankOneMixedFreeWindingTest
    rw [← integral_const_mul,← integral_indicator (measurableSet_crossoverRankOneOpenWindingChart m)]
    apply integral_congr_ae
    filter_upwards [ae_crossoverRankOneOpenWindingChart_iff hl m] with y hy
    have hPair := crossoverRankOneFreeCoordinates_pair m (x,y)
    change crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) (e.symm (x,y))=_ at hPair
    have hb : crossoverPinnedRankOnePositive m (e.symm (x,y))=crossoverRankOneFreeArray x := by
      unfold crossoverPinnedRankOnePositive
      rw [hPair]
      rfl
    have hY : crossoverPinnedRankOneAngle m (e.symm (x,y))=crossoverRankOneRealWindingArray m y := by
      unfold crossoverPinnedRankOneAngle
      rw [hPair]
      rfl
    have hx : (fun i : Fin l ↦ (e.symm (x,y) i).1)=x := rfl
    have hMem : e.symm (x,y)∈crossoverPinnedRankOnePrincipalChart m ↔
        y∈crossoverRankOneOpenWindingChart m := by
      unfold crossoverPinnedRankOnePrincipalChart
      rw [mem_ofPred_eq,hY]
      exact hy.symm
    by_cases h : y∈crossoverRankOneOpenWindingChart m
    · simp only [F,indicator_of_mem h,indicator_of_mem (hMem.mpr h),crossoverPinnedRankOneMixedSignedTest,hb,hY,hx]
    · simp only [F,indicator_of_notMem h,indicator_of_notMem (mt hMem.mp h),mul_zero]
  refine ⟨hI.integral_prod_left.congr (Eventually.of_forall hInner),?_⟩
  rw [← (he.symm e).integral_comp e.symm.measurableEmbedding F]
  change (∫ p : V×V,(F ∘ e.symm) p ∂(volume : Measure V).prod volume)=_
  rw [integral_prod _ hI]
  exact integral_congr_ae (Eventually.of_forall hInner)

end NHBandPoisson
