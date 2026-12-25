module

public import NHBandPoisson.ProportionalPartitionCountReadout
public import Mathlib.Data.Nat.Choose.Multinomial

/-! The subpath counts in one Borel window have independent Poisson
laws, and their joint singleton probabilities factor into a total
Poisson count and a multinomial allocation. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

def planarVagueWindowCount (B : Set ℂ) (q : PlanarVagueMeasure) : ℕ :=
  planarVagueWindowCountVector (fun _ : Fin 1 ↦ B) q 0

theorem measurable_planarVagueWindowCount {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (planarVagueWindowCount B) :=
  (measurable_pi_apply (0 : Fin 1)).comp (measurable_planarVagueWindowCountVector _ (fun _ ↦ hB))

theorem map_unitPlanarPoissonLaw_planarVagueWindowCount {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    (unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map (planarVagueWindowCount B)=
      poissonMeasure (volume B).toNNReal := by
  let U (_ : Fin 1) := B
  have hU : ∀ i,MeasurableSet (U i) := fun _ ↦ hB
  have hDis (i j : Fin 1) (h : i≠j) : volume (U i∩U j)=0 := (h (Subsingleton.elim _ _)).elim
  change (unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map
    (Function.eval (0 : Fin 1) ∘ planarVagueWindowCountVector U)=_
  rw [← Measure.map_map (measurable_pi_apply (0 : Fin 1)) (measurable_planarVagueWindowCountVector U hU),
    map_unitPlanarPoissonLaw_planarVagueWindowCountVector U hU,
    PlanarPoissonSample.borelWindowCountVectorLaw_eq_product hU (fun _ ↦ hBb) hDis]
  exact (measurePreserving_eval (fun i : Fin 1 ↦ poissonMeasure (volume (U i)).toNNReal) 0).map_eq

theorem map_proportionalPlanarPoissonLaw_planarVagueWindowCount
    (p : Ioi (0:ℝ)) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    (proportionalPlanarPoissonLaw p : Measure PlanarVagueMeasure).map (planarVagueWindowCount B)=
      poissonMeasure ((p:ℝ).toNNReal * (volume B).toNNReal) := by
  let r := inverseSqrtScale p
  let F (w : ℂ) := (r:ℝ) • w
  let U := F ⁻¹' B
  have hF : Measurable F := measurable_const_smul _
  have hU : MeasurableSet U := hF hB
  have hRead : planarVagueWindowCount B ∘ dilate r=planarVagueWindowCount U := by
    funext q
    change planarVagueWindowCountVector (fun _ : Fin 1 ↦ B) (dilate r q) 0 =
      planarVagueWindowCountVector (fun _ : Fin 1 ↦ U) q 0
    rw [planarVagueWindowCountVector_dilate r _ (fun _ ↦ hB)]
  change ((unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map (dilate r)).map (planarVagueWindowCount B)=_
  rw [Measure.map_map (measurable_planarVagueWindowCount hB) (continuous_dilate_fixed _).measurable,hRead,
    map_unitPlanarPoissonLaw_planarVagueWindowCount hU (isBounded_smul_preimage_of_pos r.property hBb)]
  congr 1
  apply NNReal.eq
  change volume.real U = ((p:ℝ).toNNReal:ℝ)*volume.real B
  rw [Real.coe_toNNReal _ p.property.le,volumeReal_smul_preimage r.property hB]
  have he : (((r:ℝ)^2)⁻¹)=(p:ℝ) := by
    change (((Real.sqrt (p:ℝ))⁻¹)^2)⁻¹=_
    rw [inv_pow,inv_inv,Real.sq_sqrt p.property.le]
  rw [he]

variable {I : Type*} [Fintype I]

theorem map_independentProportionalPlanarPoissonLaw_planarVagueWindowCounts
    (p : I → Ioi (0:ℝ)) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    (independentProportionalPlanarPoissonLaw p : Measure (I → PlanarVagueMeasure)).map
      (fun q i ↦ planarVagueWindowCount B (q i))=
      poissonCountVectorLaw (fun i ↦ ((p i:ℝ).toNNReal)*(volume B).toNNReal) := by
  change (Measure.pi (fun i ↦ (proportionalPlanarPoissonLaw (p i) : Measure PlanarVagueMeasure))).map
    (fun q i ↦ planarVagueWindowCount B (q i))=_
  rw [Measure.pi_map_pi (fun _ ↦ (measurable_planarVagueWindowCount hB).aemeasurable)]
  simp only [map_proportionalPlanarPoissonLaw_planarVagueWindowCount _ hB hBb,poissonCountVectorLaw]

def multinomialAllocationWeight (p : I → ℝ≥0) (k : I → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ k:ℝ)*∏ i,(p i:ℝ)^(k i)

theorem poissonCountVectorLaw_real_singleton_eq_allocation
    (p : I → ℝ≥0) (hp : (∑ i,(p i:ℝ))=1) (a : ℝ≥0) (k : I → ℕ) :
    (poissonCountVectorLaw (fun i ↦ p i*a)).real {k}=
      (poissonMeasure a).real {∑ i,k i}*multinomialAllocationWeight p k := by
  rw [poissonCountVectorLaw_real_singleton,poissonMeasure_real_singleton,multinomialAllocationWeight]
  simp only [NNReal.coe_mul,mul_pow,mul_div_assoc]
  rw [← Finset.sum_mul,hp,one_mul,Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
  have hFact : ((∏ i,(k i).factorial:ℕ):ℝ)*(Nat.multinomial Finset.univ k:ℝ)=((∑ i,k i).factorial:ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ k
  have hNonzero : (∏ i,((k i).factorial:ℝ))≠0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hTotal : ((∑ i,k i).factorial:ℝ)≠0 := by positivity
  rw [Nat.cast_prod] at hFact
  have hInv : (∏ i,((k i).factorial:ℝ))⁻¹=
      (Nat.multinomial Finset.univ k:ℝ)/((∑ i,k i).factorial:ℝ) := by
    apply (eq_div_iff hTotal).mpr
    rw [← hFact,← mul_assoc,inv_mul_cancel₀ hNonzero,one_mul]
  rw [div_eq_mul_inv,hInv]
  ring

theorem conditional_multinomialAllocationWeight
    (p : I → ℝ≥0) (hp : (∑ i,(p i:ℝ))=1) {a : ℝ≥0} (ha : 0<a) (k : I → ℕ) :
    (poissonCountVectorLaw (fun i ↦ p i*a)).real {k}/(poissonMeasure a).real {∑ i,k i}=
      multinomialAllocationWeight p k := by
  rw [poissonCountVectorLaw_real_singleton_eq_allocation p hp, mul_div_cancel_left₀]
  rw [poissonMeasure_real_singleton]
  have ha' : (0:ℝ)<a := ha
  positivity

end NHBandPoisson
