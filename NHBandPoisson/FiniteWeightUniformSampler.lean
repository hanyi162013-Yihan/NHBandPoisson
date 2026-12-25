module

public import NHBandPoisson.UniformRingBlockGrid

/-! A finite probability weight vector admits a measurable sampler
from one uniform unit-interval coordinate, including zero weights. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Classical

namespace NHBandPoisson

def finiteWeightPrefix {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin m, if j.val < k then w j else 0

theorem finiteWeightPrefix_zero {m : ℕ} (w : Fin m → ℝ) : finiteWeightPrefix w 0 = 0 := by
  simp [finiteWeightPrefix]

theorem finiteWeightPrefix_card {m : ℕ} (w : Fin m → ℝ) : finiteWeightPrefix w m = ∑ j, w j := by
  simp [finiteWeightPrefix, Fin.isLt]

theorem monotone_finiteWeightPrefix {m : ℕ} (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
    Monotone (finiteWeightPrefix w) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro j _
  by_cases ha : j.val < a
  · simp [ha, ha.trans_le hab]
  · simp only [ha, ite_false]
    split <;> first | exact hw j | exact le_rfl

theorem finiteWeightPrefix_succ {m : ℕ} (w : Fin m → ℝ) (i : Fin m) :
    finiteWeightPrefix w (i.val + 1) = finiteWeightPrefix w i.val + w i := by
  have he (j : Fin m) :
      (if j.val < i.val + 1 then w j else 0) =
        (if j.val < i.val then w j else 0) + (if j = i then w j else 0) := by
    by_cases hj : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
      have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [hj, hlt]
  unfold finiteWeightPrefix
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem measurable_finiteWeightPrefix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {w : Ω → Fin m → ℝ}
    (hw : ∀ j, Measurable (fun x ↦ w x j)) (k : ℕ) :
    Measurable (fun x ↦ finiteWeightPrefix (w x) k) := by
  apply Finset.measurable_fun_sum
  intro j _
  by_cases h : j.val < k
  · simpa only [h, ite_true] using hw j
  · simp [h]

def finiteWeightCell {m : ℕ} (w : Fin m → ℝ) (i : Fin m) : Set ℝ :=
  Ico (finiteWeightPrefix w i.val) (finiteWeightPrefix w (i.val + 1))

theorem finiteWeightCell_in_unitInterval {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (hSum : ∑ j, w j = 1)
    (i : Fin m) : finiteWeightCell w i ⊆ Ico 0 1 := by
  intro u hu
  have hMono := monotone_finiteWeightPrefix w hw
  have hlo := hMono (Nat.zero_le i.val)
  have hhi := hMono i.isLt
  rw [finiteWeightPrefix_zero] at hlo
  rw [finiteWeightPrefix_card, hSum] at hhi
  exact ⟨hlo.trans hu.1, hu.2.trans_le hhi⟩

theorem exists_unique_finiteWeightCell {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hSum : ∑ j, w j = 1) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∃! i : Fin m, u ∈ finiteWeightCell w i := by
  have hExist : ∃ k : ℕ, u < finiteWeightPrefix w k := ⟨m, by rw [finiteWeightPrefix_card, hSum]; exact hu.2⟩
  let k := Nat.find hExist
  have hk : u < finiteWeightPrefix w k := Nat.find_spec hExist
  have hPos : 0 < k := by
    by_contra! hn
    have hz : k = 0 := by omega
    rw [hz, finiteWeightPrefix_zero] at hk
    exact (not_lt_of_ge hu.1) hk
  have hle : k ≤ m := Nat.find_min' hExist (by rw [finiteWeightPrefix_card, hSum]; exact hu.2)
  let i : Fin m := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  have hLeft : finiteWeightPrefix w i.val ≤ u := by
    apply le_of_not_gt
    exact Nat.find_min hExist (by dsimp [i, k]; omega)
  have hC : u ∈ finiteWeightCell w i := ⟨hLeft, hi.symm ▸ hk⟩
  refine ⟨i, hC, fun j hj ↦ ?_⟩
  have hMono := monotone_finiteWeightPrefix w hw
  rcases lt_trichotomy j.val i.val with hlt | he | hgt
  · exact ((hj.2.trans_le (hMono hlt)).not_ge hC.1).elim
  · exact Fin.ext he
  · exact ((hC.2.trans_le (hMono hgt)).not_ge hj.1).elim

def sampleFiniteWeightVector {m : ℕ} [NeZero m] (w : Fin m → ℝ) (u : ℝ) : Fin m :=
  if h : ∃ i, u ∈ finiteWeightCell w i then h.choose else 0

theorem sampleFiniteWeightVector_eq_iff {m : ℕ} [NeZero m] {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hSum : ∑ j, w j = 1) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (i : Fin m) :
    sampleFiniteWeightVector w u = i ↔ u ∈ finiteWeightCell w i := by
  obtain ⟨j, hj, hUniq⟩ := exists_unique_finiteWeightCell hw hSum hu
  have hExist : ∃ k, u ∈ finiteWeightCell w k := ⟨j, hj⟩
  rw [sampleFiniteWeightVector, dite_eq_left hExist]
  refine ⟨fun he ↦ he ▸ hExist.choose_spec, fun hi ↦ ?_⟩
  exact (hUniq _ hExist.choose_spec).trans (hUniq _ hi).symm

theorem measurable_sampleFiniteWeightVector {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} [NeZero m]
    {w : Ω → Fin m → ℝ} (hm : ∀ j, Measurable (fun x ↦ w x j))
    (hw : ∀ x j, 0 ≤ w x j) (hSum : ∀ x, ∑ j, w x j = 1) :
    Measurable (fun p : Ω × ℝ ↦ sampleFiniteWeightVector (w p.1) p.2) := by
  apply measurable_to_countable'
  intro i
  let U : Set (Ω × ℝ) := Prod.snd ⁻¹' Ico (0 : ℝ) 1
  let B : Set (Ω × ℝ) := {p | p.2 ∈ finiteWeightCell (w p.1) i}
  have hU : MeasurableSet U := measurable_snd measurableSet_Ico
  have hB : MeasurableSet B := by
    apply MeasurableSet.inter
    · exact measurableSet_le ((measurable_finiteWeightPrefix hm i.val).comp measurable_fst) measurable_snd
    · exact measurableSet_lt measurable_snd ((measurable_finiteWeightPrefix hm (i.val + 1)).comp measurable_fst)
  have he : (fun p : Ω × ℝ ↦ sampleFiniteWeightVector (w p.1) p.2) ⁻¹' {i} =
      B ∪ (if i = 0 then Uᶜ else ∅) := by
    ext p
    by_cases hp : p ∈ U
    · have h := sampleFiniteWeightVector_eq_iff (hw p.1) (hSum p.1) hp i
      change sampleFiniteWeightVector (w p.1) p.2 = i ↔ _
      rw [h]
      by_cases hi : i = 0 <;> simp [B, U, hp, hi]
    · have hEmpty : ¬ ∃ j, p.2 ∈ finiteWeightCell (w p.1) j :=
        fun ⟨j, hj⟩ ↦ hp (finiteWeightCell_in_unitInterval (hw p.1) (hSum p.1) j hj)
      have hB' : p ∉ B := fun hn ↦ hEmpty ⟨i, hn⟩
      change sampleFiniteWeightVector (w p.1) p.2 = i ↔ _
      rw [sampleFiniteWeightVector, dite_eq_right hEmpty]
      by_cases hi : i = 0
      · simp [hi, hB', hp]
      · simp [hi, Ne.symm hi, hB']
  rw [he]
  exact hB.union (by split <;> first | exact hU.compl | exact MeasurableSet.empty)

theorem map_uniformBlockLocationLaw_sampleFiniteWeightVector {m : ℕ} [NeZero m]
    (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hSum : ∑ j, w j = 1) :
    uniformBlockLocationLaw.map (sampleFiniteWeightVector w) = ∑ i, ENNReal.ofReal (w i) • Measure.dirac i := by
  have hM : Measurable (sampleFiniteWeightVector w) := by
    have h := measurable_sampleFiniteWeightVector (Ω := Unit) (w := fun _ : Unit ↦ w)
      (fun _ ↦ measurable_const) (fun _ ↦ hw) (fun _ ↦ hSum)
    exact h.comp ((measurable_const (a := ())).prodMk measurable_id)
  apply Measure.ext_of_singleton
  intro i
  have hEq : sampleFiniteWeightVector w ⁻¹' {i} =ᵐ[uniformBlockLocationLaw] finiteWeightCell w i := by
    filter_upwards [ae_mem_Ico_uniformBlockLocationLaw] with u hu
    exact propext (sampleFiniteWeightVector_eq_iff hw hSum hu i)
  have hCell : MeasurableSet (finiteWeightCell w i) := measurableSet_Ico
  rw [Measure.map_apply hM (measurableSet_singleton i), measure_congr hEq,
    uniformBlockLocationLaw, Measure.restrict_apply hCell,
    inter_eq_left.mpr ((finiteWeightCell_in_unitInterval hw hSum i).trans Ico_subset_Icc_self)]
  change volume (Ico (finiteWeightPrefix w i.val) (finiteWeightPrefix w (i.val + 1))) = _
  rw [Real.volume_Ico, finiteWeightPrefix_succ, add_sub_cancel_left, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton i),
    indicator_apply, mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem map_prod_uniformBlockLocationLaw_sampleFiniteWeights {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    [NeZero m] (μ : Measure Ω) [IsFiniteMeasure μ] {w : Ω → Fin m → ℝ}
    (hm : ∀ j, Measurable (fun x ↦ w x j)) (hw : ∀ x j, 0 ≤ w x j) (hSum : ∀ x, ∑ j, w x j = 1) :
    (μ.prod uniformBlockLocationLaw).map (fun p ↦ (p.1, sampleFiniteWeightVector (w p.1) p.2)) =
      Measure.sum (fun i : Fin m ↦ (μ.withDensity (fun x ↦ ENNReal.ofReal (w x i))).map
        (fun x ↦ (x, i))) := by
  let ν := uniformBlockLocationLaw
  let f (p : Ω × ℝ) := sampleFiniteWeightVector (w p.1) p.2
  let g (p : Ω × ℝ) := (p.1, f p)
  have hf : Measurable f := measurable_sampleFiniteWeightVector hm hw hSum
  have hg : Measurable g := measurable_fst.prodMk hf
  have : IsFiniteMeasure ((μ.prod ν).map g) := inferInstance
  apply Measure.ext_prod
  intro A C hA hC
  let H (i : Fin m) (x : Ω) : ℝ≥0∞ := if i ∈ C then ENNReal.ofReal (w x i) else 0
  have hH (i : Fin m) : Measurable (H i) := by
    by_cases hi : i ∈ C
    · simpa only [H, hi, ite_true] using (hm i).ennreal_ofReal
    · simp [H, hi]
  have hSlice (x : Ω) : ν ((fun u : ℝ ↦ f (x, u)) ⁻¹' C) = ∑ i, H i x := by
    have hS : Measurable (fun u : ℝ ↦ f (x, u)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [← Measure.map_apply hS hC]
    change (uniformBlockLocationLaw.map (sampleFiniteWeightVector (w x))) C = _
    rw [map_uniformBlockLocationLaw_sampleFiniteWeightVector (w x) (hw x) (hSum x), Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C
    · rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hi, mul_one, show H i x = _ from ite_eq_left hi]
    · rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hC, indicator_of_notMem hi, mul_zero,
        show H i x = 0 from ite_eq_right hi]
  have hPre (x : Ω) : ν (Prod.mk x ⁻¹' (g ⁻¹' (A ×ˢ C))) =
      A.indicator (fun x ↦ ∑ i, H i x) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' (g ⁻¹' (A ×ˢ C)) = (fun u : ℝ ↦ f (x, u)) ⁻¹' C by
        ext u; simp [g, hx], hSlice]
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' (g ⁻¹' (A ×ˢ C)) = ∅ by ext u; simp [g, hx], measure_empty]
  change ((μ.prod ν).map g) (A ×ˢ C) = _
  rw [Measure.map_apply hg (hA.prod hC), Measure.prod_apply (hg (hA.prod hC))]
  simp_rw [hPre]
  rw [lintegral_indicator hA, lintegral_finsetSum _ (fun i _ ↦ hH i), Measure.sum_apply _ (hA.prod hC), tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hM : Measurable (fun x : Ω ↦ (x, i)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hM (hA.prod hC)]
  by_cases hi : i ∈ C
  · rw [show (fun x : Ω ↦ (x, i)) ⁻¹' (A ×ˢ C) = A by ext x; simp [hi], withDensity_apply _ hA]
    simp only [H, hi, ite_true]
  · rw [show (fun x : Ω ↦ (x, i)) ⁻¹' (A ×ˢ C) = ∅ by ext x; simp [hi], measure_empty]
    simp [H, hi]

end NHBandPoisson
