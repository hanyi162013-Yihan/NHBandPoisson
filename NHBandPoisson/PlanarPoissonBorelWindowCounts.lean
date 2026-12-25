module

public import NHBandPoisson.PlanarPoissonBorelWindowLaplace

/-! The exact joint law of bounded Borel counts is obtained from
independent Poisson counts on the regions of fixed window membership. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson.PlanarPoissonSample

variable {I : Type*} [Fintype I]

theorem borelWindowCountVectorLaw_eq_product {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hDis : ∀ i j,i≠j → volume (B i∩B j)=0) :
    borelWindowCountVectorLaw B=planarPoissonWindowCountVectorLaw B := by
  let : IsProbabilityMeasure (borelWindowCountVectorLaw B) :=
    isProbabilityMeasure_borelWindowCountVectorLaw hB
  apply measure_eq_of_countVectorLaplace
  intro a
  let t (i : I) := (a i:ℝ)
  have hF (i : I) : (volume : Measure ℂ) (B i)≠∞ :=
    ne_top_of_le_ne_top (hBb i).isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
  change (∫ k : I→ℕ,Real.exp (-(∑ i,t i*(k i:ℝ))) ∂borelWindowCountVectorLaw B)=_
  rw [integral_borelWindowCountVectorLaw_laplace hB hBb t (fun i ↦ Nat.cast_nonneg _),
    unitPlanarPoissonLaplace_windowStep_disjoint hB hF hDis t]
  have he (k : I→ℕ) : Real.exp (-(∑ i,t i*(k i:ℝ)))=∏ i,(Real.exp (-t i))^(k i) := by
    simp_rw [← Real.exp_nat_mul,mul_neg,mul_comm (t _) (_:ℝ)]
    rw [← Real.exp_sum,Finset.sum_neg_distrib]
  change _=∫ k : I→ℕ,Real.exp (-(∑ i,t i*(k i:ℝ))) ∂planarPoissonWindowCountVectorLaw B
  simp_rw [he]
  unfold planarPoissonWindowCountVectorLaw
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) ↦ (Real.exp (-t i))^k)]
  simp_rw [PlanarPoissonWindow.integral_poisson_pow]
  rfl

theorem borelWindowCountVectorLaw_singleton_eq_product {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hDis : ∀ i j,i≠j → volume (B i∩B j)=0) (k : I→ℕ) :
    borelWindowCountVectorLaw B {k}=∏ i,poissonMeasure (volume (B i)).toNNReal {k i} := by
  rw [borelWindowCountVectorLaw_eq_product hB hBb hDis,planarPoissonWindowCountVectorLaw_singleton]

/-- Region where the set of windows containing a point is exactly `J`. -/
def windowMembershipRegion (B : I→Set ℂ) (J : Finset I) : Set ℂ :=
  {w | ∀ i,w∈B i ↔ i∈J}

/-- Nonempty membership patterns are the ones that contribute to some count. -/
abbrev WindowMembershipPatterns (I : Type*) := {J : Finset I // J.Nonempty}

theorem measurableSet_windowMembershipRegion {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (J : Finset I) : MeasurableSet (windowMembershipRegion B J) := by
  classical
  change MeasurableSet {w | ∀ i,w∈B i ↔ i∈J}
  rw [show {w | ∀ i,w∈B i ↔ i∈J}=(⋂ i,{w | w∈B i ↔ i∈J}) by ext w; simp]
  apply MeasurableSet.iInter
  intro i
  by_cases h : i∈J
  · simpa only [h,iff_true,Set.setOf_mem_eq] using hB i
  · rw [show {w | w∈B i ↔ i∈J}=(B i)ᶜ by ext w; simp [h]]
    exact (hB i).compl

theorem isBounded_windowMembershipRegion {B : I→Set ℂ}
    (hB : ∀ i,Bornology.IsBounded (B i)) (J : WindowMembershipPatterns I) :
    Bornology.IsBounded (windowMembershipRegion B J.val) := by
  obtain ⟨i,hi⟩ := J.property
  exact (hB i).subset (fun _ hw ↦ (hw i).mpr hi)

theorem pairwise_disjoint_windowMembershipRegion (B : I→Set ℂ) :
    Pairwise (fun J K : WindowMembershipPatterns I ↦
      Disjoint (windowMembershipRegion B J.val) (windowMembershipRegion B K.val)) := by
  intro J K hJK
  apply disjoint_left.mpr
  intro w hwJ hwK
  apply hJK
  apply Subtype.ext
  apply Finset.ext
  intro i
  exact (hwJ i).symm.trans (hwK i)

/-- Sum the independent cell counts over the cells contained in each window. -/
noncomputable def windowCountsOfMembershipCounts (k : WindowMembershipPatterns I→ℕ) (i : I) : ℕ := by
  classical
  exact ∑ J∈Finset.univ.filter (fun J : WindowMembershipPatterns I ↦ i∈J.val),k J

private theorem union_windowMembershipRegion_eq (B : I→Set ℂ) (i : I) :
    (⋃ J : WindowMembershipPatterns I,⋃ (_ : i∈J.val),windowMembershipRegion B J.val)=B i := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨J,hJ⟩ := mem_iUnion.mp hw
    obtain ⟨hi,hMem⟩ := mem_iUnion.mp hJ
    exact (hMem i).mpr hi
  · intro hw
    let J : Finset I := Finset.univ.filter (fun j ↦ w∈B j)
    have he (j : I) : j∈J ↔ w∈B j := by simp [J]
    let P : WindowMembershipPatterns I := ⟨J,⟨i,(he i).mpr hw⟩⟩
    exact mem_iUnion.mpr ⟨P,mem_iUnion.mpr ⟨(he i).mpr hw,fun j ↦ (he j).symm⟩⟩

theorem windowCountsOfMembershipCounts_natCast_eq_measure
    (μ : Measure ℂ) {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (k : WindowMembershipPatterns I→ℕ)
    (hK : ∀ J : WindowMembershipPatterns I,μ (windowMembershipRegion B J.val)=(k J:ℝ≥0∞))
    (i : I) :
    (windowCountsOfMembershipCounts k i:ℝ≥0∞)=μ (B i) := by
  classical
  let C (J : WindowMembershipPatterns I) := windowMembershipRegion B J.val
  let T := Finset.univ.filter (fun J : WindowMembershipPatterns I ↦ i∈J.val)
  have hU : (⋃ J∈T,C J)=B i := by
    simpa only [T,Finset.mem_filter,Finset.mem_univ,true_and,C] using union_windowMembershipRegion_eq B i
  have hD : Set.PairwiseDisjoint (T:Set (WindowMembershipPatterns I)) C :=
    (pairwise_disjoint_windowMembershipRegion B).set_pairwise _
  have hMass : μ (B i)=∑ J∈T,μ (C J) := by
    rw [← hU,measure_biUnion_finset hD (fun J _ ↦ measurableSet_windowMembershipRegion hB J.val)]
  change ((∑ J∈T,k J:ℕ):ℝ≥0∞)=μ (B i)
  rw [Nat.cast_sum,hMass]
  exact Finset.sum_congr rfl fun J _ ↦ (hK J).symm

private theorem natCast_floor_atoms_apply (x : State) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    (⌊(atoms x B).toReal⌋₊:ℝ≥0∞)=atoms x B := by
  obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_bounded x hB hBb
  rw [hn,ENNReal.toReal_natCast,Nat.floor_natCast]

theorem borelWindowCountVectorLaw_eq_membershipProduct {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) :
    borelWindowCountVectorLaw B=
      (planarPoissonWindowCountVectorLaw (fun J : WindowMembershipPatterns I ↦
        windowMembershipRegion B J.val)).map windowCountsOfMembershipCounts := by
  classical
  let C (J : WindowMembershipPatterns I) := windowMembershipRegion B J.val
  have hC (J : WindowMembershipPatterns I) : MeasurableSet (C J) := measurableSet_windowMembershipRegion hB _
  have hCb (J : WindowMembershipPatterns I) : Bornology.IsBounded (C J) := isBounded_windowMembershipRegion hBb J
  have hCd (J K : WindowMembershipPatterns I) (h : J≠K) : volume (C J∩C K)=0 :=
    by rw [(pairwise_disjoint_windowMembershipRegion B h).inter_eq,measure_empty]
  have hSum (x : State) (i : I) :
      windowCountsOfMembershipCounts (fun J ↦ ⌊(atoms x (C J)).toReal⌋₊) i=⌊(atoms x (B i)).toReal⌋₊ := by
    have h := windowCountsOfMembershipCounts_natCast_eq_measure (atoms x) hB
      (fun J ↦ ⌊(atoms x (C J)).toReal⌋₊)
      (fun J ↦ (natCast_floor_atoms_apply x (hC J) (hCb J)).symm) i
    rw [← natCast_floor_atoms_apply x (hB i) (hBb i)] at h
    exact_mod_cast h
  change borelWindowCountVectorLaw B=
    (planarPoissonWindowCountVectorLaw C).map windowCountsOfMembershipCounts
  rw [← borelWindowCountVectorLaw_eq_product hC hCb hCd]
  unfold borelWindowCountVectorLaw
  rw [Measure.map_map Measurable.of_discrete (measurable_borelWindowCountVector hC)]
  congr 1
  funext x i
  exact (hSum x i).symm

end NHBandPoisson.PlanarPoissonSample
