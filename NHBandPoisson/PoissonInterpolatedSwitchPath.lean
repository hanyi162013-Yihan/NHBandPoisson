module

public import NHBandPoisson.PoissonSwitchFourthMoment
public import NHBandPoisson.PoissonSwitchVarianceRealLength
public import NHBandPoisson.UnitMeshIncrementFourthMoment
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.UnitInterval

/-! Linear interpolation of centered Poisson switch counts on an
integer mesh gives continuous paths with a uniform fourth-moment
bound on every time increment. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonInterpolatedCenteredSwitchPath (n : ℕ) (p : State) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ unitMeshInterpolation n (fun j ↦ centeredPoissonUnitSwitchCount (j:ℝ) p)
    ((t:ℝ)*(n:ℝ))/Real.sqrt (n:ℝ),
    ((continuous_unitMeshInterpolation n _).comp
      (continuous_subtype_val.mul continuous_const)).div_const _⟩

theorem measurable_poissonInterpolatedCenteredSwitchPath (n : ℕ) :
    Measurable (poissonInterpolatedCenteredSwitchPath n) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  change Measurable (fun p ↦ unitMeshInterpolation n (fun j ↦ centeredPoissonUnitSwitchCount (j:ℝ) p)
    ((t:ℝ)*(n:ℝ))/Real.sqrt (n:ℝ))
  unfold unitMeshInterpolation
  refine (Finset.measurable_fun_sum _ (fun j _ ↦ ?_)).div_const _
  exact (measurable_centeredPoissonUnitSwitchCount (j:ℝ)).const_mul _

@[simp] theorem poissonInterpolatedCenteredSwitchPath_zero (n : ℕ) (p : State) :
    poissonInterpolatedCenteredSwitchPath n p 0 = 0 := by
  change unitMeshInterpolation n (fun j ↦ centeredPoissonUnitSwitchCount (j:ℝ) p)
    (0*(n:ℝ))/Real.sqrt (n:ℝ) = 0
  rw [zero_mul,unitMeshInterpolation_zero,zero_div]

def poissonInterpolatedCenteredSwitchPathLaw (n : ℕ) : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨law.map (poissonInterpolatedCenteredSwitchPath n),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_poissonInterpolatedCenteredSwitchPath n).aemeasurable).mpr inferInstance⟩

set_option maxHeartbeats 4000000 in
theorem exists_integrable_poissonInterpolatedCenteredSwitchPath_sub_four_and_le :
    ∃ B > (0:ℝ), ∀ (n : ℕ) (s t : unitInterval),
      Integrable (fun p ↦ (poissonInterpolatedCenteredSwitchPath n p t-
        poissonInterpolatedCenteredSwitchPath n p s)^4) law ∧
      (∫ p, (poissonInterpolatedCenteredSwitchPath n p t-
        poissonInterpolatedCenteredSwitchPath n p s)^4 ∂law) ≤ B*((t:ℝ)-(s:ℝ))^2 := by
  obtain ⟨B,hB,hBlock⟩ := exists_integral_centeredPoissonUnitSwitchSum_four_le_translate
  let X (j : ℕ) := centeredPoissonUnitSwitchCount (j:ℝ)
  have hBlock' (i k : ℕ) :
      Integrable (fun p ↦ (∑ j ∈ Finset.range k, X (i+j) p)^4) law ∧
      (∫ p, (∑ j ∈ Finset.range k, X (i+j) p)^4 ∂law) ≤ B*(k:ℝ)^2 := by
    let f (p : State) (j : ℕ) := X (i+j) p
    have he (p : State) :
        (∑ j : Fin k, centeredPoissonUnitSwitchCount ((i:ℝ)+j.val) p) =
        ∑ j ∈ Finset.range k, X (i+j) p := by
      change (∑ j : Fin k, centeredPoissonUnitSwitchCount ((i:ℝ)+j.val) p) =
        ∑ j ∈ Finset.range k, f p j
      rw [← Fin.sum_univ_eq_sum_range (f p)]
      simp only [f,X,Nat.cast_add]
    simpa only [he] using hBlock (i:ℝ) k
  have hSame (n : ℕ) (s t : unitInterval) : (∀ p,
      (poissonInterpolatedCenteredSwitchPath n p t-poissonInterpolatedCenteredSwitchPath n p s)^4 =
      (poissonInterpolatedCenteredSwitchPath n p s-poissonInterpolatedCenteredSwitchPath n p t)^4) := by
    intro p
    ring
  have hSorted : ∀ (n : ℕ) (s t : unitInterval), s ≤ t →
      Integrable (fun p ↦ (poissonInterpolatedCenteredSwitchPath n p t-
        poissonInterpolatedCenteredSwitchPath n p s)^4) law ∧
      (∫ p, (poissonInterpolatedCenteredSwitchPath n p t-
        poissonInterpolatedCenteredSwitchPath n p s)^4 ∂law) ≤ 81*B*((t:ℝ)-(s:ℝ))^2 := by
    intro n s t hst
    rcases n.eq_zero_or_pos with hn | hn
    · subst n
      have he (p : State) (u : unitInterval) : poissonInterpolatedCenteredSwitchPath 0 p u = 0 := by
        simp [poissonInterpolatedCenteredSwitchPath]
      simp only [he,sub_self,zero_pow (by decide : (4:ℕ) ≠ 0),integral_zero]
      exact ⟨integrable_const _,by positivity⟩
    · let u := (s:ℝ)*(n:ℝ)
      let v := (t:ℝ)*(n:ℝ)
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      have hu : 0 ≤ u := mul_nonneg s.2.1 hn'.le
      have huv : u ≤ v := mul_le_mul_of_nonneg_right hst hn'.le
      have hv : v ≤ n := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 hn'.le
      let F (p : State) := unitMeshInterpolation n (fun j ↦ X j p) v-
        unitMeshInterpolation n (fun j ↦ X j p) u
      have hI : Integrable (fun p ↦ (F p)^4) law ∧
          (∫ p, (F p)^4 ∂law) ≤ 81*B*(v-u)^2 :=
        integrable_unitMeshInterpolation_sub_four_and_le
          (fun j ↦ measurable_centeredPoissonUnitSwitchCount (j:ℝ)) hB.le hBlock' hu huv hv
      have he (p : State) : (poissonInterpolatedCenteredSwitchPath n p t-
          poissonInterpolatedCenteredSwitchPath n p s)^4 = ((n:ℝ)^2)⁻¹*(F p)^4 := by
        change (unitMeshInterpolation n (fun j ↦ X j p) v/Real.sqrt (n:ℝ)-
          unitMeshInterpolation n (fun j ↦ X j p) u/Real.sqrt (n:ℝ))^4 = _
        rw [← sub_div,div_pow,show (Real.sqrt (n:ℝ))^4 = (n:ℝ)^2 by
          rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hn'.le]]
        exact div_eq_inv_mul _ _
      simp only [he]
      refine ⟨hI.1.const_mul _,?_⟩
      rw [integral_const_mul]
      calc
        _ ≤ ((n:ℝ)^2)⁻¹*(81*B*(v-u)^2) := mul_le_mul_of_nonneg_left hI.2 (by positivity)
        _ = _ := by
          dsimp [v,u]
          field_simp
  refine ⟨81*B,by positivity,fun n s t ↦ ?_⟩
  rcases le_total s t with h | h
  · exact hSorted n s t h
  · simpa only [hSame n t s,← neg_sub (t:ℝ) (s:ℝ),neg_sq] using hSorted n t s h

theorem ae_poissonLineSwitchCountReal_sub_eq_unitCount :
    ∀ᵐ p ∂law, ∀ j : ℕ, poissonLineSwitchCountReal ((j+1:ℕ):ℝ) p-
      poissonLineSwitchCountReal (j:ℝ) p = (poissonUnitSwitchCount (j:ℝ) p:ℝ) := by
  apply ae_all_iff.mpr
  intro j
  filter_upwards [ae_poissonLineSwitchCountReal_split (a:=(j:ℝ)) (r:=(j:ℝ)+1)
    (Nat.cast_nonneg _) (by linarith),ae_poissonUnitSwitchCount_coe (j:ℝ)] with p hp hN
  rw [Nat.cast_add,Nat.cast_one]
  change poissonLineSwitchCountReal ((j:ℝ)+1) p = poissonLineSwitchCountReal (j:ℝ) p+
    (poissonLineSwitchCount (Ioo (j:ℝ) ((j:ℝ)+1)) p).toReal at hp
  rw [hp,← hN,ENNReal.toReal_natCast,add_sub_cancel_left]

end NHBandPoisson.PlanarPoissonSample
