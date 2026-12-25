module

public import NHBandPoisson.UnitDyadicPathLaw
public import NHBandPoisson.UnitIntervalReflectPath
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! A path reflected at the first crossing observed on a dyadic grid.
The selection only inspects values up to the chosen time. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

def firstAboveIndex {n : ℕ} (a : ℝ) (x : Fin (n+1) → ℝ) : Fin (n+1) :=
  let S := Finset.univ.filter fun i ↦ a < x i
  if h : S.Nonempty then S.min' h else Fin.last n

theorem firstAboveIndex_eq_iff {n : ℕ} (a : ℝ) (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    firstAboveIndex a x = j ↔
      (j = Fin.last n ∨ a < x j) ∧ ∀ i < j, x i ≤ a := by
  classical
  let S := Finset.univ.filter fun i ↦ a < x i
  change (if h : S.Nonempty then S.min' h else Fin.last n) = j ↔ _
  split_ifs with h
  · have hMin := Finset.min'_mem S h
    have hAt : a < x (S.min' h) := (Finset.mem_filter.mp hMin).2
    have hBefore (i : Fin (n+1)) (hi : i < S.min' h) : x i ≤ a :=
      le_of_not_gt fun hx ↦ hi.not_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hx⟩))
    constructor
    · rintro rfl
      exact ⟨Or.inr hAt,hBefore⟩
    · rintro ⟨hj,hjBefore⟩
      apply le_antisymm
      · rcases hj with rfl | hj
        · exact Fin.le_last _
        · exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)
      · exact le_of_not_gt fun hlt ↦ hAt.not_ge (hjBefore _ hlt)
  · have hAll (i : Fin (n+1)) : x i ≤ a :=
      le_of_not_gt fun hi ↦ h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    exact ⟨fun hj ↦ ⟨Or.inl hj.symm,fun i _ ↦ hAll i⟩,
      fun ⟨hj,_⟩ ↦ (hj.resolve_right (hAll j).not_gt).symm⟩

theorem firstAboveIndex_congr_of_agree {n : ℕ} (a : ℝ)
    {x y : Fin (n+1) → ℝ} {j : Fin (n+1)} (h : ∀ i ≤ j, x i = y i) :
    firstAboveIndex a x = j ↔ firstAboveIndex a y = j := by
  rw [firstAboveIndex_eq_iff,firstAboveIndex_eq_iff,h j le_rfl]
  exact and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ by rw [h i hi.le]

theorem firstAboveIndex_le_of_lt {n : ℕ} {a : ℝ} {x : Fin (n+1) → ℝ} {j : Fin (n+1)}
    (h : a < x j) : firstAboveIndex a x ≤ j := by
  apply le_of_not_gt
  intro hj
  exact h.not_ge ((firstAboveIndex_eq_iff a x _).mp rfl |>.2 j hj)

theorem measurable_firstAboveIndex (n : ℕ) (a : ℝ) :
    Measurable (firstAboveIndex (n:=n) a) := by
  refine measurable_to_countable' (f:=firstAboveIndex (n:=n) a) ?_
  intro j
  have he : firstAboveIndex a ⁻¹' {j} =
      ({x : Fin (n+1) → ℝ | j = Fin.last n} ∪ {x | a < x j}) ∩
        ⋂ i : Fin (n+1), {x | i < j → x i ≤ a} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,firstAboveIndex_eq_iff,
      mem_inter_iff,mem_union,mem_ofPred_eq,mem_iInter]
  rw [he]
  refine (MeasurableSet.union (by by_cases h : j = Fin.last n <;> simp [h])
    (measurableSet_lt measurable_const (measurable_pi_apply j))).inter (MeasurableSet.iInter fun i ↦ ?_)
  by_cases hi : i < j
  · simpa only [hi,true_implies] using measurableSet_le (measurable_pi_apply i) measurable_const
  · simp [hi]

theorem measurable_countable_selector {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {J : X → I} {F : I → X → Y} (hJ : Measurable J) (hF : ∀ i, Measurable (F i)) :
    Measurable (fun x ↦ F (J x) x) :=
  (measurable_from_prod_countable_left (f:=fun p : X × I ↦ F p.2 p.1) hF).comp
    (measurable_id.prodMk hJ)

theorem measurePreserving_countable_selector {X I : Type*} [MeasurableSpace X]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {μ : Measure X} {J : X → I} {F : I → X → X}
    (hJ : Measurable J) (hF : ∀ i, MeasurePreserving (F i) μ μ)
    (hInv : ∀ i x, J (F i x) = i ↔ J x = i) :
    MeasurePreserving (fun x ↦ F (J x) x) μ μ := by
  have hG := measurable_countable_selector hJ (fun i ↦ (hF i).measurable)
  refine ⟨hG,Measure.ext fun A hA ↦ ?_⟩
  let B (i : I) := J ⁻¹' {i} ∩ A
  have hB (i) : MeasurableSet (B i) := (hJ (measurableSet_singleton i)).inter hA
  have hOne : (⋃ i, B i) = A := by
    ext x
    simp [B]
  have hTwo : (fun x ↦ F (J x) x) ⁻¹' A = ⋃ i, F i ⁻¹' B i := by
    ext x
    simp only [mem_preimage,mem_iUnion,B,mem_inter_iff,mem_singleton_iff,hInv]
    constructor
    · exact fun hx ↦ ⟨J x,rfl,hx⟩
    · rintro ⟨i,hi,hx⟩
      exact hi.symm ▸ hx
  have hDis (i j : I) (hij : i ≠ j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hDis' (i j : I) (hij : i ≠ j) : Disjoint (F i ⁻¹' B i) (F j ⁻¹' B j) := by
    apply disjoint_left.mpr
    intro x hi hj
    have hi' : J x = i := (hInv i x).mp hi.1
    have hj' : J x = j := (hInv j x).mp hj.1
    exact hij (hi'.symm.trans hj')
  rw [Measure.map_apply hG hA,hTwo,← hOne,measure_iUnion hDis' (fun i ↦ (hF i).measurable (hB i)),
    measure_iUnion hDis hB]
  congr 1
  funext i
  rw [← Measure.map_apply (hF i).measurable (hB i),(hF i).map_eq]

def unitDyadicFirstAbove (m : ℕ) (a : ℝ) (f : C(unitInterval, ℝ)) : unitInterval :=
  unitDyadicGrid m (firstAboveIndex a (unitDyadicPathEval m f))

theorem measurable_unitDyadicFirstAbove (m : ℕ) (a : ℝ) :
    Measurable (unitDyadicFirstAbove m a) :=
  (measurable_of_countable (unitDyadicGrid m)).comp
    ((measurable_firstAboveIndex _ a).comp (continuous_unitDyadicPathEval m).measurable)

def unitDyadicReflectPath (m : ℕ) (a : ℝ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  unitIntervalReflectPath (unitDyadicFirstAbove m a f) f

theorem measurable_unitDyadicReflectPath (m : ℕ) (a : ℝ) : Measurable (unitDyadicReflectPath m a) :=
  measurable_countable_selector (J:=firstAboveIndex a ∘ unitDyadicPathEval m)
    (F:=fun i ↦ unitIntervalReflectPath (unitDyadicGrid m i)) ((measurable_firstAboveIndex _ a).comp
    (continuous_unitDyadicPathEval m).measurable)
    (fun i ↦ (continuous_unitIntervalReflectPath (unitDyadicGrid m i)).measurable)

end NHBandPoisson
