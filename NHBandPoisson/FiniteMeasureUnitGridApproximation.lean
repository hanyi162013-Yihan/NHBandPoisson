module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! A continuous test on the unit interval can be integrated up to
a controlled error using only the masses of a finite interval grid. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

def unitGridCell (m j : ℕ) : Set ℝ := Ico ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m)

theorem measurableSet_unitGridCell (m j : ℕ) : MeasurableSet (unitGridCell m j) := measurableSet_Ico

private theorem exists_mem_unitGridCell {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ico 0 1) :
    ∃ j < m, t ∈ unitGridCell m j := by
  have hM : 0 < (m:ℝ) := by exact_mod_cast hm
  let x := (m:ℝ)*t
  have hx₀ : 0 ≤ x := mul_nonneg hM.le ht.1
  have hx₁ : x < m := by dsimp only [x]; simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 hM
  let j := ⌊x⌋₊
  have hjL : (j:ℝ) ≤ x := Nat.floor_le hx₀
  have hj : j < m := by exact_mod_cast hjL.trans_lt hx₁
  refine ⟨j,hj,?_⟩
  change (j:ℝ)/m ≤ t ∧ t < (((j+1:ℕ):ℝ)/m)
  refine ⟨(div_le_iff₀ hM).mpr ?_, (lt_div_iff₀ hM).mpr ?_⟩
  · rw [mul_comm t]
    exact hjL
  · rw [mul_comm t,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one x

private theorem disjoint_unitGridCell_of_ne {m i j : ℕ} (hm : 0 < m) (hij : i ≠ j) :
    Disjoint (unitGridCell m i) (unitGridCell m j) := by
  have hM : 0 < (m:ℝ) := by exact_mod_cast hm
  apply disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hb : ((i+1:ℕ):ℝ)/m ≤ (j:ℝ)/m :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt h)) hM.le
    exact (hi.2.trans_le (hb.trans hj.1)).false
  · have hb : ((j+1:ℕ):ℝ)/m ≤ (i:ℝ)/m :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt h)) hM.le
    exact (hj.2.trans_le (hb.trans hi.1)).false

theorem exists_unitGrid_integral_error_le (f : BoundedContinuousFunction ℝ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ μ : FiniteMeasure ℝ, (μ : Measure ℝ) (Ico 0 1)ᶜ = 0 →
      |(∫ t, f t ∂(μ : Measure ℝ)) -
        ∑ j ∈ Finset.range m, (μ : Measure ℝ).real (unitGridCell m j)*f ((j:ℝ)/m)| ≤
          ε*(μ : Measure ℝ).real univ := by
  have hUni : UniformContinuousOn f (Icc (0:ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ,hδ,hD⟩ := Metric.uniformContinuousOn_iff.mp hUni ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let M := m+1
  have hM : 0 < M := Nat.succ_pos m
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hMesh : 1/(M:ℝ) < δ := by simpa only [M,Nat.cast_add,Nat.cast_one] using hm
  refine ⟨M,hM,?_⟩
  intro μ hSupport
  let H (j : ℕ) (t : ℝ) := (unitGridCell M j).indicator (fun _ ↦ f ((j:ℝ)/M)) t
  let G (t : ℝ) := ∑ j ∈ Finset.range M, H j t
  have hI (j : ℕ) : Integrable (H j) (μ : Measure ℝ) :=
    (integrable_const _).indicator (measurableSet_unitGridCell _ _)
  have hG : Integrable G (μ : Measure ℝ) := integrable_finsetSum _ (fun j _ ↦ hI j)
  have hInt : (∫ t, G t ∂(μ : Measure ℝ)) =
      ∑ j ∈ Finset.range M, (μ : Measure ℝ).real (unitGridCell M j)*f ((j:ℝ)/M) := by
    unfold G
    rw [integral_finsetSum _ (fun j _ ↦ hI j)]
    exact Finset.sum_congr rfl (fun j _ ↦ by
      simpa only [H,smul_eq_mul] using integral_indicator_const (μ := (μ : Measure ℝ))
        (f ((j:ℝ)/M)) (measurableSet_unitGridCell M j))
  have hAEC : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ Ico (0:ℝ) 1 :=
    (measure_eq_zero_iff_ae_notMem.mp hSupport).mono fun _ h ↦ not_not.mp h
  have hErr : ∀ᵐ t ∂(μ : Measure ℝ), ‖f t-G t‖ ≤ ε := by
    filter_upwards [hAEC] with t ht
    obtain ⟨j,hj,hT⟩ := exists_mem_unitGridCell hM ht
    have hGj : G t = f ((j:ℝ)/M) := by
      unfold G
      rw [Finset.sum_eq_single j]
      · exact indicator_of_mem hT _
      · intro i _ hi
        exact indicator_of_notMem (fun hMem ↦ disjoint_left.mp (disjoint_unitGridCell_of_ne hM hi) hMem hT) _
      · exact fun hn ↦ (hn (Finset.mem_range.mpr hj)).elim
    have hLow : (j:ℝ)/M ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg j) hMr.le,(div_le_one hMr).mpr (by exact_mod_cast hj.le)⟩
    have hDist : dist t ((j:ℝ)/M) < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hT.1)]
      apply lt_trans _ hMesh
      have he : (((j+1:ℕ):ℝ)/M) = (j:ℝ)/M+1/(M:ℝ) := by rw [Nat.cast_add,Nat.cast_one,add_div]
      exact sub_lt_iff_lt_add.mpr (by rw [add_comm,← he]; exact hT.2)
    have hF := hD t (Ico_subset_Icc_self ht) ((j:ℝ)/M) hLow hDist
    rw [hGj,← dist_eq_norm]
    exact hF.le
  rw [← hInt,← integral_sub (f.integrable (μ := (μ : Measure ℝ))) hG,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const hErr

end NHBandPoisson
