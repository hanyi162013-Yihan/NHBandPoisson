module

public import NHBandPoisson.PoissonWindowCountVariation

/-! A box with at most one hit is close in total variation to
independent Poisson counts with the same one-hit probabilities. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

/-- The count vector of one point falling in window `i`. -/
noncomputable def unitCountVector (i : I) : I→ℕ := by
  classical
  exact Pi.single i 1

@[simp] theorem unitCountVector_apply_self (i : I) : unitCountVector i i=1 := by
  classical
  simp [unitCountVector]

theorem unitCountVector_apply_of_ne {i j : I} (h : j≠i) : unitCountVector i j=0 := by
  classical
  simp [unitCountVector,h]

theorem unitCountVector_ne_zero (i : I) : unitCountVector i≠0 := by
  intro h
  have he := congrFun h i
  simp only [unitCountVector_apply_self,Pi.zero_apply,Nat.one_ne_zero] at he

theorem unitCountVector_injective : Function.Injective (unitCountVector (I:=I)) := by
  intro i j h
  by_contra hn
  have he := congrFun h i
  rw [unitCountVector_apply_self,unitCountVector_apply_of_ne hn] at he
  exact Nat.one_ne_zero he

/-- Independent Poisson counts with a specified vector of rates. -/
noncomputable def poissonCountVectorLaw (ρ : I→ℝ≥0) : Measure (I→ℕ) :=
  Measure.pi (fun i ↦ poissonMeasure (ρ i))

instance (ρ : I→ℝ≥0) : IsProbabilityMeasure (poissonCountVectorLaw ρ) := by
  unfold poissonCountVectorLaw
  infer_instance

theorem poissonCountVectorLaw_real_singleton (ρ : I→ℝ≥0) (k : I→ℕ) :
    (poissonCountVectorLaw ρ).real {k}=
      Real.exp (-(∑ i,(ρ i:ℝ)))*∏ i,(ρ i:ℝ)^(k i)/(k i).factorial := by
  have he : ({k}:Set (I→ℕ))=univ.pi (fun i ↦ {k i}) := by
    ext m
    simp only [mem_singleton_iff,Set.mem_pi,mem_univ,true_implies]
    exact funext_iff
  rw [measureReal_def,poissonCountVectorLaw,he,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [← measureReal_def,poissonMeasure_real_singleton,mul_div_assoc]
  rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib]

theorem poissonCountVectorLaw_real_zero (ρ : I→ℝ≥0) :
    (poissonCountVectorLaw ρ).real {0}=Real.exp (-(∑ i,(ρ i:ℝ))) := by
  rw [poissonCountVectorLaw_real_singleton]
  simp

theorem poissonCountVectorLaw_real_unit (ρ : I→ℝ≥0) (i : I) :
    (poissonCountVectorLaw ρ).real {unitCountVector i}=
      Real.exp (-(∑ j,(ρ j:ℝ)))*(ρ i:ℝ) := by
  classical
  rw [poissonCountVectorLaw_real_singleton,Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [unitCountVector_apply_of_ne hj]
    norm_num
  · simp

def atMostOneCountSupport (I : Type*) : Set (I→ℕ) := insert 0 (range unitCountVector)

set_option maxHeartbeats 1000000 in
/-- Le Cam's one-box bound for a categorical count vector. -/
theorem abs_categoricalCountLaw_sub_poisson_le
    (μ : Measure (I→ℕ)) [IsProbabilityMeasure μ] (ρ : I→ℝ≥0)
    (hSupport : μ (atMostOneCountSupport I)ᶜ=0)
    (hMass : ∀ i,μ.real {unitCountVector i}=(ρ i:ℝ)) (S : Set (I→ℕ)) :
    |μ.real S-(poissonCountVectorLaw ρ).real S|≤(∑ i,(ρ i:ℝ))^2 := by
  classical
  let Q := poissonCountVectorLaw ρ
  let p := ∑ i,(ρ i:ℝ)
  let U := Finset.univ.image (unitCountVector (I:=I))
  let K := insert 0 U
  have hp : 0≤p := Finset.sum_nonneg fun _ _ ↦ NNReal.zero_le_coe
  have h₀U : (0:I→ℕ)∉U := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact unitCountVector_ne_zero i hi
  have hK : (K:Set (I→ℕ))=atMostOneCountSupport I := by
    ext x
    simp [K,U,atMostOneCountSupport]
  have hKm : MeasurableSet (K:Set (I→ℕ)) := K.finite_toSet.measurableSet
  have hSum (T : Set (I→ℕ)) :
      μ.real T=∑ x∈K.filter (fun x ↦ x∈T),μ.real {x} := by
    let H := K.filter (fun x ↦ x∈T)
    have hH : (H:Set (I→ℕ))=T∩(K:Set (I→ℕ)) := by ext x; simp [H,and_comm]
    have hNull : μ (T\(K:Set (I→ℕ)))=0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (hK.symm ▸ hSupport)
    have h := measureReal_inter_add_sdiff (μ:=μ) (s:=T) hKm
    rw [show μ.real (T\(K:Set (I→ℕ)))=0 by rw [measureReal_def,hNull,ENNReal.toReal_zero],
      add_zero,← hH,← sum_measureReal_singleton H] at h
    exact h.symm
  have hm₀ : μ.real {0}+p=1 := by
    have hAll : μ.real (univ:Set (I→ℕ))=1 := by simp [measureReal_def]
    have he : 1=(∑ x∈K,μ.real {x}) := by simpa [hAll] using hSum univ
    change 1=(∑ x∈insert 0 U,μ.real {x}) at he
    rw [Finset.sum_insert h₀U] at he
    unfold U at he
    rw [Finset.sum_image (fun i _ j _ h ↦ unitCountVector_injective h)] at he
    simp_rw [hMass] at he
    exact he.symm
  have hExp : 1-p≤Real.exp (-p) := by
    linarith [Real.add_one_le_exp (-p)]
  have hNonneg : 0≤1-Real.exp (-p) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  have hMaxZero : max (μ.real {0}-Q.real {0}) 0=0 := by
    have he : Q.real {0}=Real.exp (-p) := poissonCountVectorLaw_real_zero ρ
    rw [he,max_eq_right]
    linarith
  have hMaxUnit (i : I) : max (μ.real {unitCountVector i}-Q.real {unitCountVector i}) 0=
      (ρ i:ℝ)*(1-Real.exp (-p)) := by
    have he : Q.real {unitCountVector i}=Real.exp (-p)*(ρ i:ℝ) :=
      poissonCountVectorLaw_real_unit ρ i
    rw [hMass,he,show (ρ i:ℝ)-Real.exp (-p)*(ρ i:ℝ)=(ρ i:ℝ)*(1-Real.exp (-p)) by ring]
    exact max_eq_left (mul_nonneg NNReal.zero_le_coe hNonneg)
  have hUpper (T : Set (I→ℕ)) : μ.real T-Q.real T≤p^2 := by
    let H := K.filter (fun x ↦ x∈T)
    have hH : (H:Set (I→ℕ))⊆T := fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hQ : Q.real H≤Q.real T := measureReal_mono hH
    have hQa := sum_measureReal_singleton (μ:=Q) H
    have hμ := hSum T
    change μ.real T=∑ x∈H,μ.real {x} at hμ
    calc
      _≤(∑ x∈H,μ.real {x})-(∑ x∈H,Q.real {x}) := by rw [hμ,hQa]; linarith
      _≤∑ x∈H,max (μ.real {x}-Q.real {x}) 0 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
      _≤∑ x∈K,max (μ.real {x}-Q.real {x}) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ le_max_right _ _)
      _=p*(1-Real.exp (-p)) := by
        change (∑ x∈insert 0 U,max (μ.real {x}-Q.real {x}) 0)=_
        rw [Finset.sum_insert h₀U,hMaxZero,zero_add]
        unfold U
        rw [Finset.sum_image (fun i _ j _ h ↦ unitCountVector_injective h)]
        simp_rw [hMaxUnit,← Finset.sum_mul]
        rfl
      _≤p^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith [hExp]) hp
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hOther := hUpper Sᶜ
  rw [probReal_compl_eq_one_sub hS,probReal_compl_eq_one_sub hS] at hOther
  change |μ.real S-Q.real S|≤p^2
  exact abs_le.mpr ⟨by linarith, hUpper S⟩

end NHBandPoisson
