module

public import NHBandPoisson.UnitIntervalGeneralizedInverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.ProjIcc

/-! At a uniform argument, a monotone unit-interval profile and
its inverse have exactly opposite signed discrepancies in law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def unitIntervalUniformReal : Measure ℝ :=
  volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitIntervalUniformReal where
  measure_univ := by simp [unitIntervalUniformReal,Real.volume_Icc]

def unitIntervalProfileDiscrepancy (F : unitInterval → unitInterval) (t : ℝ) : ℝ :=
  (F (projIcc 0 1 zero_le_one t):ℝ)-t

theorem measurable_unitIntervalProfileDiscrepancy {F : unitInterval → unitInterval} (hF : Monotone F) :
    Measurable (unitIntervalProfileDiscrepancy F) :=
  (show Measurable (fun t ↦ (F (projIcc 0 1 zero_le_one t):ℝ)) from
    (show Monotone (fun t ↦ (F (projIcc 0 1 zero_le_one t):ℝ)) from
      fun _ _ h ↦ hF (monotone_projIcc zero_le_one h)).measurable).sub measurable_id

private theorem unitIntervalProfileDiscrepancy_at {F : unitInterval → unitInterval} (t : unitInterval) :
    unitIntervalProfileDiscrepancy F (t:ℝ) = (F t:ℝ)-(t:ℝ) := by
  have he : projIcc 0 1 zero_le_one (t:ℝ) = t := by
    apply Subtype.ext
    change max 0 (min 1 (t:ℝ)) = (t:ℝ)
    rw [min_eq_right t.2.2,max_eq_right t.2.1]
  rw [unitIntervalProfileDiscrepancy,he]

private def uniformDiscrepancyTail (g : ℝ → ℝ) (d : ℝ) : Set ℝ :=
  Icc 0 1 ∩ {t | d < g t}

private theorem volume_uniformDiscrepancyTail_le_of_shift
    (g : ℝ → ℝ) (d : ℝ) (M : ℝ≥0∞)
    (h : ∀ ε > (0:ℝ), volume (uniformDiscrepancyTail g (d+ε)) ≤ M) :
    volume (uniformDiscrepancyTail g d) ≤ M := by
  let a (n : ℕ) := 1/((n:ℝ)+1)
  let B (n : ℕ) := uniformDiscrepancyTail g (d+a n)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hB : Monotone B := by
    intro m n hmn t ht
    have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have hA : a n ≤ a m := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨ht.1,(add_le_add_right hA d).trans_lt ht.2⟩
  have hEq : uniformDiscrepancyTail g d = ⋃ n : ℕ, B n := by
    ext t
    constructor
    · intro ht
      have hδ : 0 < g t-d := sub_pos.mpr ht.2
      obtain ⟨n,hn⟩ := (ha.eventually (gt_mem_nhds hδ)).exists
      exact mem_iUnion.mpr ⟨n,ht.1,by change d+a n < g t; linarith⟩
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      have hN : 0 < a n := by unfold a; positivity
      exact ⟨hn.1,(lt_add_of_pos_right _ hN).trans hn.2⟩
  rw [hEq,hB.measure_iUnion]
  exact iSup_le fun n ↦ h (a n) (by unfold a; positivity)

private theorem volume_le_volume_of_shift {A B : Set ℝ} (c : ℝ)
    (h : ∀ t ∈ A, t+c ∈ B) : volume A ≤ volume B :=
  (measure_mono (show A ⊆ (fun t ↦ t+c) ⁻¹' B from h)).trans_eq
    (measure_preimage_add_right volume c B)

private theorem volume_unitIntervalInverseDiscrepancyTail
    {F : unitInterval → unitInterval} (hF : Monotone F) {d : ℝ} (hd : 0 ≤ d) :
    let f := unitIntervalProfileDiscrepancy F
    let q := unitIntervalProfileDiscrepancy (unitIntervalGeneralizedInverse F)
    volume (uniformDiscrepancyTail f d) = volume (uniformDiscrepancyTail (fun t ↦ -q t) d) ∧
      volume (uniformDiscrepancyTail (fun t ↦ -f t) d) = volume (uniformDiscrepancyTail q d) := by
  intro f q
  let Q := unitIntervalGeneralizedInverse F
  constructor <;> apply le_antisymm <;> apply volume_uniformDiscrepancyTail_le_of_shift <;> intro ε hε
  · apply volume_le_volume_of_shift (d+ε/2)
    intro t ht
    let T : unitInterval := ⟨t,ht.1⟩
    have hFt : d+ε < (F T:ℝ)-t := by
      have h : d+ε < unitIntervalProfileDiscrepancy F (T:ℝ) := ht.2
      rwa [unitIntervalProfileDiscrepancy_at] at h
    let u := t+(d+ε/2)
    have hu : u ∈ Icc 0 1 := ⟨by dsimp [u]; linarith [T.2.1],by dsimp [u]; linarith [(F T).2.2]⟩
    let U : unitInterval := ⟨u,hu⟩
    have hU : U ≤ F T := by change u ≤ (F T:ℝ); dsimp [u]; linarith
    have hQ : (Q U:ℝ) ≤ t := unitIntervalGeneralizedInverse_le hU
    refine ⟨hu,?_⟩
    change d < -unitIntervalProfileDiscrepancy Q (U:ℝ)
    rw [unitIntervalProfileDiscrepancy_at]
    change d < -((Q U:ℝ)-u)
    dsimp [u]
    linarith
  · apply volume_le_volume_of_shift (-(d+ε/2))
    intro u hu
    let U : unitInterval := ⟨u,hu.1⟩
    have hQu : d+ε < u-(Q U:ℝ) := by
      have h : d+ε < -unitIntervalProfileDiscrepancy Q (U:ℝ) := hu.2
      rw [unitIntervalProfileDiscrepancy_at] at h
      change d+ε < -((Q U:ℝ)-u) at h
      linarith
    let t := u+(-(d+ε/2))
    have ht : t ∈ Icc 0 1 := ⟨by dsimp [t]; linarith [(Q U).2.1],by dsimp [t]; linarith [U.2.2]⟩
    let T : unitInterval := ⟨t,ht⟩
    have hQ : Q U < T := by change (Q U:ℝ) < t; dsimp [t]; linarith
    have hF' : u ≤ (F T:ℝ) := level_le_of_unitIntervalGeneralizedInverse_lt hF hQ
    refine ⟨ht,?_⟩
    change d < unitIntervalProfileDiscrepancy F (T:ℝ)
    rw [unitIntervalProfileDiscrepancy_at]
    change d < (F T:ℝ)-t
    dsimp [t]
    linarith
  · apply volume_le_volume_of_shift (-(d+ε/2))
    intro t ht
    let T : unitInterval := ⟨t,ht.1⟩
    have hFt : d+ε < t-(F T:ℝ) := by
      have h : d+ε < -unitIntervalProfileDiscrepancy F (T:ℝ) := ht.2
      rw [unitIntervalProfileDiscrepancy_at] at h
      change d+ε < -((F T:ℝ)-t) at h
      linarith
    let u := t+(-(d+ε/2))
    have hu : u ∈ Icc 0 1 := ⟨by dsimp [u]; linarith [(F T).2.1],by dsimp [u]; linarith [T.2.2]⟩
    let U : unitInterval := ⟨u,hu⟩
    have hU : F T < U := by change (F T:ℝ) < u; dsimp [u]; linarith
    have hQ : t ≤ (Q U:ℝ) := le_unitIntervalGeneralizedInverse_of_lt_level hF hU
    refine ⟨hu,?_⟩
    change d < unitIntervalProfileDiscrepancy Q (U:ℝ)
    rw [unitIntervalProfileDiscrepancy_at]
    change d < (Q U:ℝ)-u
    dsimp [u]
    linarith
  · apply volume_le_volume_of_shift (d+ε/2)
    intro u hu
    let U : unitInterval := ⟨u,hu.1⟩
    have hQu : d+ε < (Q U:ℝ)-u := by
      have h : d+ε < unitIntervalProfileDiscrepancy Q (U:ℝ) := hu.2
      rwa [unitIntervalProfileDiscrepancy_at] at h
    let t := u+(d+ε/2)
    have ht : t ∈ Icc 0 1 := ⟨by dsimp [t]; linarith [U.2.1],by dsimp [t]; linarith [(Q U).2.2]⟩
    let T : unitInterval := ⟨t,ht⟩
    have hQ : T < Q U := by change t < (Q U:ℝ); dsimp [t]; linarith
    have hF' : (F T:ℝ) < u := lt_level_of_lt_unitIntervalGeneralizedInverse hQ
    refine ⟨ht,?_⟩
    change d < -unitIntervalProfileDiscrepancy F (T:ℝ)
    rw [unitIntervalProfileDiscrepancy_at]
    change d < -((F T:ℝ)-t)
    dsimp [t]
    linarith

private theorem map_unitIntervalUniformReal_Ioi {f : ℝ → ℝ} (hf : Measurable f) (d : ℝ) :
    unitIntervalUniformReal.map f (Ioi d) = volume (uniformDiscrepancyTail f d) := by
  rw [Measure.map_apply hf measurableSet_Ioi,unitIntervalUniformReal,
    Measure.restrict_apply (hf measurableSet_Ioi),inter_comm]
  rfl

private theorem map_unitIntervalUniformReal_Iio {f : ℝ → ℝ} (hf : Measurable f) (d : ℝ) :
    unitIntervalUniformReal.map f (Iio d) = volume (uniformDiscrepancyTail (fun t ↦ -f t) (-d)) := by
  rw [Measure.map_apply hf measurableSet_Iio,unitIntervalUniformReal,
    Measure.restrict_apply (hf measurableSet_Iio),inter_comm]
  congr 1
  ext t
  simp [uniformDiscrepancyTail]

set_option maxHeartbeats 8500000 in
theorem map_unitIntervalProfileDiscrepancy_eq_inverse_neg
    {F : unitInterval → unitInterval} (hF : Monotone F) :
    unitIntervalUniformReal.map (unitIntervalProfileDiscrepancy F) =
      unitIntervalUniformReal.map (fun t ↦ -unitIntervalProfileDiscrepancy (unitIntervalGeneralizedInverse F) t) := by
  let f := unitIntervalProfileDiscrepancy F
  let q := unitIntervalProfileDiscrepancy (unitIntervalGeneralizedInverse F)
  let μ := unitIntervalUniformReal.map f
  let ν := unitIntervalUniformReal.map (fun t ↦ -q t)
  have hf : Measurable f := measurable_unitIntervalProfileDiscrepancy hF
  have hq : Measurable q := measurable_unitIntervalProfileDiscrepancy (monotone_unitIntervalGeneralizedInverse F)
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hqNeg : Measurable (fun t ↦ -q t) := hq.neg
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hqNeg.aemeasurable).mpr inferInstance
  change μ = ν
  apply Measure.ext_of_Iic
  intro x
  by_cases hx : 0 ≤ x
  · have hTail : μ (Ioi x) = ν (Ioi x) := by
      change unitIntervalUniformReal.map f (Ioi x) = unitIntervalUniformReal.map (fun t ↦ -q t) (Ioi x)
      rw [map_unitIntervalUniformReal_Ioi hf,map_unitIntervalUniformReal_Ioi hqNeg]
      exact (volume_unitIntervalInverseDiscrepancyTail hF hx).1
    rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top μ _),
      measure_compl measurableSet_Ioi (measure_ne_top ν _),measure_univ,measure_univ,hTail]
  · have hTail (y : ℝ) (hy : y ≤ 0) : μ (Iio y) = ν (Iio y) := by
      change unitIntervalUniformReal.map f (Iio y) = unitIntervalUniformReal.map (fun t ↦ -q t) (Iio y)
      rw [map_unitIntervalUniformReal_Iio hf,map_unitIntervalUniformReal_Iio hqNeg]
      simp only [neg_neg]
      exact (volume_unitIntervalInverseDiscrepancyTail hF (neg_nonneg.mpr hy)).2
    have hX : 0 < -x := neg_pos.mpr (lt_of_not_ge hx)
    let a (n : ℕ) := x+(-x)*(1/((n:ℝ)+1))
    have ha₀ (n : ℕ) : x < a n := lt_add_of_pos_right _ (mul_pos hX (by positivity))
    have ha₁ (n : ℕ) : a n ≤ 0 := by
      have h : 1/((n:ℝ)+1) ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      have hM := mul_le_mul_of_nonneg_left h hX.le
      dsimp [a]
      linarith
    have ha : Tendsto a atTop (𝓝 x) := by
      simpa only [mul_zero,add_zero] using
        (tendsto_const_nhds (x:=x)).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-x))
    have hA : Iic x = ⋂ n : ℕ, Iio (a n) := by
      ext y
      refine ⟨fun hy ↦ mem_iInter.mpr fun n ↦ (show y ≤ x from hy).trans_lt (ha₀ n),?_⟩
      intro hy
      exact ge_of_tendsto ha (Eventually.of_forall fun n ↦ (show y < a n from mem_iInter.mp hy n).le)
    have hAnti : Antitone (fun n ↦ Iio (a n)) := by
      intro m n hmn
      apply Iio_subset_Iio
      have h : (m:ℝ) ≤ n := by exact_mod_cast hmn
      have hD : 1/((n:ℝ)+1) ≤ 1/((m:ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact add_le_add_right (mul_le_mul_of_nonneg_left hD hX.le) _
    rw [hA,hAnti.measure_iInter (μ:=μ) (fun _ ↦ measurableSet_Iio.nullMeasurableSet)
      ⟨0,measure_ne_top μ _⟩,hAnti.measure_iInter (μ:=ν) (fun _ ↦ measurableSet_Iio.nullMeasurableSet)
      ⟨0,measure_ne_top ν _⟩]
    exact iInf_congr fun n ↦ hTail (a n) (ha₁ n)

theorem integral_unitIntervalProfileDiscrepancy_eq_inverse_neg
    {F : unitInterval → unitInterval} (hF : Monotone F) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ t, g (unitIntervalProfileDiscrepancy F t) ∂unitIntervalUniformReal) =
      ∫ t, g (-unitIntervalProfileDiscrepancy (unitIntervalGeneralizedInverse F) t) ∂unitIntervalUniformReal := by
  have hNeg : Measurable (fun t ↦ -unitIntervalProfileDiscrepancy (unitIntervalGeneralizedInverse F) t) :=
    (measurable_unitIntervalProfileDiscrepancy (monotone_unitIntervalGeneralizedInverse F)).neg
  rw [← integral_map (measurable_unitIntervalProfileDiscrepancy hF).aemeasurable hg.aestronglyMeasurable,
    map_unitIntervalProfileDiscrepancy_eq_inverse_neg hF,integral_map hNeg.aemeasurable hg.aestronglyMeasurable]

end NHBandPoisson
