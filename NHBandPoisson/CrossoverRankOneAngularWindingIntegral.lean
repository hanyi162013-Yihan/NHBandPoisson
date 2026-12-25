module

public import NHBandPoisson.CrossoverRankOnePrincipalAngles

/-! The free principal angular chart is the sum of its
admissible winding sectors with constant Haar density. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "T" => (2*Real.pi)
local notation "A" => AddCircle T
local instance : Fact (0<T) := ⟨by positivity⟩

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ
local notation "I" => Ioc (-Real.pi) Real.pi

def crossoverRankOneOpenWindingChart (m : ℤ) : Set V :=
  {z | ∀ i : J, crossoverRankOneRealWindingArray m z i∈I}

theorem measurableSet_crossoverRankOneOpenWindingChart (m : ℤ) :
    MeasurableSet (crossoverRankOneOpenWindingChart (l:=l) m) := by
  rw [crossoverRankOneOpenWindingChart,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i : J ↦
    measurableSet_Ioc.preimage (((continuous_apply i).comp
      (continuous_crossoverRankOneRealWindingArray m)).measurable)

theorem measurable_crossoverRankOneClosedPrincipalAngles :
    Measurable (crossoverRankOneClosedPrincipalAngles (l:=l)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_crossoverRankOnePrincipalAngle.comp
  change Measurable (fun v : Fin l → A ↦ crossoverRankOneFreeCircleArray v i)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [crossoverRankOneFreeCircleArray,Fin.snoc_last]
    exact (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j).neg
  · simp only [crossoverRankOneFreeCircleArray,Fin.snoc_castSucc]
    exact measurable_pi_apply j

private theorem crossoverRankOneOpenWindingChart_subset_box (m : ℤ) :
    crossoverRankOneOpenWindingChart (l:=l) m ⊆ univ.pi (fun _ ↦ I) := by
  intro z hz
  rw [Set.mem_univ_pi]
  intro i
  have hi := hz i.castSucc
  simpa only [crossoverRankOneRealWindingArray,Fin.snoc_castSucc] using hi

set_option maxHeartbeats 1900000 in
theorem lintegral_crossoverRankOneClosedPrincipalAngles
    (F : (J → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ v : Fin l → A, F (crossoverRankOneClosedPrincipalAngles v)
      ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) =
      ((ENNReal.ofReal T)⁻¹)^l *
        ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
          ∫⁻ z in crossoverRankOneOpenWindingChart m, F (crossoverRankOneRealWindingArray m z) := by
  let ν := Measure.pi (fun _ : Fin l ↦ (AddCircle.haarAddCircle : Measure A))
  let s : Set V := univ.pi (fun _ ↦ I)
  let W := crossoverRankOneAdmissibleWindings (l+1)
  let x (v : Fin l → A) (i : Fin l) := crossoverRankOnePrincipalAngle (v i)
  let v (z : V) (i : Fin l) := (z i:A)
  let G (z : V) := F (crossoverRankOneClosedPrincipalAngles (v z))
  let H (m : ℤ) (z : V) := F (crossoverRankOneRealWindingArray m z)
  let D := crossoverRankOneOpenWindingChart (l:=l)
  have hx : Measurable x := measurable_pi_iff.mpr fun i ↦
    measurable_crossoverRankOnePrincipalAngle.comp (measurable_pi_apply i)
  have hV : Measurable v := measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have hG : Measurable G := hF.comp (measurable_crossoverRankOneClosedPrincipalAngles.comp hV)
  have hH (m : ℤ) : Measurable (H m) := hF.comp (continuous_crossoverRankOneRealWindingArray m).measurable
  have hs : MeasurableSet s := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)
  have hBack (w : Fin l → A) : v (x w)=w := funext fun i ↦ coe_crossoverRankOnePrincipalAngle (w i)
  have hForw (z : V) (hz : z∈s) : x (v z)=z := by
    funext i
    exact crossoverRankOnePrincipalAngle_coe ((Set.mem_univ_pi.mp hz) i)
  have hPoint (z : V) : s.indicator G z=∑ m ∈ W, (D m).indicator (H m) z := by
    by_cases hz : z∈s
    · obtain ⟨m,hm,hM⟩ := exists_crossoverRankOneRealWindingArray_eq_closed (v z)
      change crossoverRankOneRealWindingArray m (x (v z))=crossoverRankOneClosedPrincipalAngles (v z) at hM
      rw [hForw z hz] at hM
      have hZ : z∈D m := by
        intro i
        rw [hM]
        exact crossoverRankOnePrincipalAngle_mem _
      rw [indicator_of_mem hz,Finset.sum_eq_single_of_mem m hm,indicator_of_mem hZ]
      · unfold H G
        rw [hM]
      · intro m' _ hm'
        apply indicator_of_notMem
        intro hz'
        have h' := crossoverRankOneRealWindingArray_eq_of_principal (v z) m'
          (by rw [show crossoverRankOnePrincipalAngle ∘ v z=x (v z) from rfl,hForw z hz]; exact hz')
        change crossoverRankOneRealWindingArray m' (x (v z))=crossoverRankOneClosedPrincipalAngles (v z) at h'
        rw [hForw z hz,← hM] at h'
        have hSum := congrArg (fun y : J → ℝ ↦ ∑ i, y i) h'
        rw [sum_crossoverRankOneRealWindingArray,sum_crossoverRankOneRealWindingArray] at hSum
        exact hm' (by exact_mod_cast mul_left_cancel₀ (show T≠0 by positivity) hSum)
    · rw [indicator_of_notMem hz,Finset.sum_eq_zero]
      exact fun m _ ↦ indicator_of_notMem
        (fun h ↦ hz (crossoverRankOneOpenWindingChart_subset_box m h)) _
  change (∫⁻ w, F (crossoverRankOneClosedPrincipalAngles w) ∂ν) =
    ((ENNReal.ofReal T)⁻¹)^l*∑ m ∈ W, ∫⁻ z in D m, H m z
  calc
    _ = ∫⁻ w, G (x w) ∂ν := lintegral_congr fun w ↦ by simp only [G,hBack]
    _ = ∫⁻ z, G z ∂ν.map x := (lintegral_map hG hx).symm
    _ = _ := by
      rw [show ν.map x=((ENNReal.ofReal T)⁻¹)^l • (volume : Measure V).restrict s
        from map_crossoverRankOneFreePrincipalAngles,lintegral_smul_measure,smul_eq_mul,← lintegral_indicator hs]
      simp_rw [hPoint]
      rw [lintegral_finsetSum W (fun m _ ↦ (hH m).indicator (measurableSet_crossoverRankOneOpenWindingChart m))]
      simp_rw [lintegral_indicator (measurableSet_crossoverRankOneOpenWindingChart _)]
      rfl

theorem map_crossoverRankOneClosedPrincipalAngles :
    (Measure.pi (fun _ : Fin l ↦ (AddCircle.haarAddCircle : Measure A))).map crossoverRankOneClosedPrincipalAngles =
      ((ENNReal.ofReal T)⁻¹)^l •
        ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
          ((volume : Measure V).restrict (crossoverRankOneOpenWindingChart m)).map
            (crossoverRankOneRealWindingArray m) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF measurable_crossoverRankOneClosedPrincipalAngles,lintegral_smul_measure,smul_eq_mul,
    lintegral_finsetSum_measure,lintegral_crossoverRankOneClosedPrincipalAngles F hF]
  simp_rw [lintegral_map hF (continuous_crossoverRankOneRealWindingArray _).measurable]

end NHBandPoisson
