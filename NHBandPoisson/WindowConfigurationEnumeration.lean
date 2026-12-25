module

public import NHBandPoisson.WindowFactorialDensities
public import NHBandPoisson.PlanarVaguePolish
public import Mathlib.Order.Prod.Lex.Basic

/-! A measurable enumeration of finite planar counting measures. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def complexLexKey (z : ℂ) : Lex (ℝ × ℝ) := toLex (z.re,z.im)

private theorem injective_complexLexKey : Injective complexLexKey := by
  intro x y h
  have h' := congrArg ofLex h
  exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

def sortedWindowStates : Set WindowConfigurationState :=
  {p | (∀ i : ℕ, p.1 ≤ i → p.2 i = 0) ∧
    (∀ i j : ℕ, i < j → j < p.1 → complexLexKey (p.2 i) ≤ complexLexKey (p.2 j))}

private theorem measurableSet_sortedWindowStates : MeasurableSet sortedWindowStates := by
  classical
  have hX (i : ℕ) : Measurable (fun p : WindowConfigurationState ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hN : Measurable (fun p : WindowConfigurationState ↦ p.1) := measurable_fst
  change MeasurableSet
    ({p : WindowConfigurationState | ∀ i : ℕ, p.1 ≤ i → p.2 i = 0} ∩
      {p : WindowConfigurationState | ∀ i j : ℕ, i < j → j < p.1 →
        complexLexKey (p.2 i) ≤ complexLexKey (p.2 j)})
  apply MeasurableSet.inter
  · rw [show {p : WindowConfigurationState | ∀ i : ℕ, p.1 ≤ i → p.2 i = 0} =
        ⋂ i : ℕ, {p : WindowConfigurationState | p.1 ≤ i}ᶜ ∪ {p | p.2 i = 0} by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,imp_iff_not_or]]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_le hN measurable_const).compl.union
      (measurableSet_eq_fun (hX i) measurable_const)
  · rw [show {p : WindowConfigurationState | ∀ i j : ℕ, i < j → j < p.1 →
        complexLexKey (p.2 i) ≤ complexLexKey (p.2 j)} =
        ⋂ i : ℕ, ⋂ j : ℕ, {p : WindowConfigurationState | i < j}ᶜ ∪
          ({p : WindowConfigurationState | j < p.1}ᶜ ∪
            {p | complexLexKey (p.2 i) ≤ complexLexKey (p.2 j)}) by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,imp_iff_not_or]]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply (MeasurableSet.const _).compl.union
    apply (measurableSet_lt measurable_const hN).compl.union
    simp only [complexLexKey,Prod.Lex.toLex_le_toLex,ofPred_or,ofPred_and]
    exact (measurableSet_lt (Complex.continuous_re.measurable.comp (hX i))
      (Complex.continuous_re.measurable.comp (hX j))).union
      ((measurableSet_eq_fun (Complex.continuous_re.measurable.comp (hX i))
        (Complex.continuous_re.measurable.comp (hX j))).inter
        (measurableSet_le (Complex.continuous_im.measurable.comp (hX i))
          (Complex.continuous_im.measurable.comp (hX j))))

private theorem mass_singleton_listConfiguration (l : List ℂ) (z : ℂ) :
    (listConfiguration l).measure {z} = (l.count z : ℝ≥0∞) := by
  classical
  rw [measure_listConfiguration]
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons,Measure.add_apply,ih,Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : a = z
    · subst a
      simp [Nat.cast_add,add_comm]
    · simp [h]

theorem windowStatePoints_perm_of_configuration_eq {p q : WindowConfigurationState}
    (h : FinitePlanarPoisson.configuration p = FinitePlanarPoisson.configuration q) :
    (windowStatePoints p).Perm (windowStatePoints q) := by
  classical
  rw [List.perm_iff_count]
  intro z
  have he := congrArg (fun p : PlanarVagueMeasure ↦ p.measure {z}) h
  rw [← listConfiguration_windowStatePoints p,← listConfiguration_windowStatePoints q,
    mass_singleton_listConfiguration,mass_singleton_listConfiguration] at he
  exact_mod_cast he

def sortedWindowConfiguration (p : sortedWindowStates) : PlanarVagueMeasure :=
  FinitePlanarPoisson.configuration p.val

private theorem injective_sortedWindowConfiguration : Injective sortedWindowConfiguration := by
  rintro ⟨⟨n,x⟩,hx⟩ ⟨⟨m,y⟩,hy⟩ h
  have hP := windowStatePoints_perm_of_configuration_eq h
  have hn : n = m := by simpa only [windowStatePoints,List.length_ofFn] using hP.length_eq
  subst m
  have hp (p : WindowConfigurationState) (hp : p ∈ sortedWindowStates) :
      (windowStatePoints p).Pairwise (fun z w ↦ complexLexKey z ≤ complexLexKey w) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ hp.2 i j hij j.isLt
  have hList := List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba ↦ injective_complexLexKey (le_antisymm hab hba))
    (hp (n,x) hx) (hp (n,y) hy) hP
  have hxy : x = y := by
    funext i
    by_cases hi : i < n
    · have hxy := List.ofFn_inj.mp hList
      exact congrFun hxy (⟨i,hi⟩ : Fin n)
    · exact (hx.1 i (Nat.le_of_not_gt hi)).trans (hy.1 i (Nat.le_of_not_gt hi)).symm
  cases hxy
  rfl

theorem measurableEmbedding_sortedWindowConfiguration :
    MeasurableEmbedding sortedWindowConfiguration := by
  let := measurableSet_sortedWindowStates.standardBorel
  have h : Measurable sortedWindowConfiguration :=
    FinitePlanarPoisson.continuous_configuration.measurable.comp measurable_subtype_coe
  exact h.measurableEmbedding injective_sortedWindowConfiguration

private def stateOfPointList (l : List ℂ) : WindowConfigurationState :=
  (l.length,fun i ↦ (l[i]?).getD 0)

private theorem windowStatePoints_stateOfPointList (l : List ℂ) :
    windowStatePoints (stateOfPointList l) = l := by
  apply List.ext_getElem (by simp [windowStatePoints,stateOfPointList])
  intro i hi hj
  simp [windowStatePoints,stateOfPointList]

private theorem range_sortedWindowConfiguration :
    range sortedWindowConfiguration = range FinitePlanarPoisson.configuration := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨p.val,rfl⟩
  · rintro _ ⟨p,rfl⟩
    let l := (windowStatePoints p).mergeSort (fun z w ↦ decide (complexLexKey z ≤ complexLexKey w))
    have hp : l.Perm (windowStatePoints p) := List.mergeSort_perm _ _
    have hSorted : l.Pairwise (fun z w ↦ complexLexKey z ≤ complexLexKey w) := by
      simpa only [decide_eq_true_eq] using
        (List.pairwise_mergeSort
          (le := fun z w ↦ decide (complexLexKey z ≤ complexLexKey w))
          (fun _ _ _ ↦ by simpa only [decide_eq_true_eq] using le_trans)
          (fun _ _ ↦ by simpa only [Bool.or_eq_true,decide_eq_true_eq] using le_total _ _)
          (windowStatePoints p))
    have hState : stateOfPointList l ∈ sortedWindowStates := by
      constructor
      · intro i hi
        change (l[i]?).getD 0 = 0
        rw [List.getElem?_eq_none (show l.length ≤ i from hi)]
        rfl
      · intro i j hij hj
        have hP : (windowStatePoints (stateOfPointList l)).Pairwise
            (fun z w ↦ complexLexKey z ≤ complexLexKey w) := by
          rw [windowStatePoints_stateOfPointList]
          exact hSorted
        exact List.pairwise_ofFn.mp hP (i := ⟨i,hij.trans hj⟩) (j := ⟨j,hj⟩) hij
    refine ⟨⟨stateOfPointList l,hState⟩,?_⟩
    change FinitePlanarPoisson.configuration (stateOfPointList l) = _
    rw [← listConfiguration_windowStatePoints,windowStatePoints_stateOfPointList,
      listConfiguration_perm hp,listConfiguration_windowStatePoints]

theorem measurableSet_range_windowConfiguration :
    MeasurableSet (range FinitePlanarPoisson.configuration) :=
  range_sortedWindowConfiguration ▸ measurableEmbedding_sortedWindowConfiguration.measurableSet_range

instance : Nonempty sortedWindowStates :=
  ⟨⟨(0,fun _ ↦ 0),by
    constructor
    · intros; rfl
    · exact fun i j _ hj ↦ (Nat.not_lt_zero j hj).elim⟩⟩

/-- A Borel enumeration, with inactive coordinates set to zero. -/
def enumerateWindowConfiguration (p : PlanarVagueMeasure) : WindowConfigurationState :=
  (measurableEmbedding_sortedWindowConfiguration.invFun p).val

theorem measurable_enumerateWindowConfiguration : Measurable enumerateWindowConfiguration :=
  measurable_subtype_coe.comp measurableEmbedding_sortedWindowConfiguration.measurable_invFun

theorem configuration_enumerateWindowConfiguration {p : PlanarVagueMeasure}
    (hp : p ∈ range FinitePlanarPoisson.configuration) :
    FinitePlanarPoisson.configuration (enumerateWindowConfiguration p) = p := by
  rw [← range_sortedWindowConfiguration] at hp
  obtain ⟨q,rfl⟩ := hp
  exact congrArg sortedWindowConfiguration
    (measurableEmbedding_sortedWindowConfiguration.leftInverse_invFun q)

end NHBandPoisson
