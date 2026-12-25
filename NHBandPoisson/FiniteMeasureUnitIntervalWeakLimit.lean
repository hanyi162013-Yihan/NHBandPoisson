module

public import NHBandPoisson.FiniteMeasureUnitGridApproximation

/-! Cumulative masses determine weak convergence for finite measures
supported on the unit interval. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem measureReal_Ico_eq_sub_Iio (M : FiniteMeasure ℝ) {a b : ℝ} (hab : a ≤ b) :
    (M : Measure ℝ).real (Ico a b) = (M : Measure ℝ).real (Iio b)-(M : Measure ℝ).real (Iio a) := by
  have he : Iio b = Iio a ∪ Ico a b := by
    ext t
    simp only [mem_Iio,mem_union,mem_Ico]
    constructor
    · exact fun ht ↦ (lt_or_ge t a).elim Or.inl (fun h ↦ Or.inr ⟨h,ht⟩)
    · rintro (h | h)
      · exact h.trans_le hab
      · exact h.2
  have hD : Disjoint (Iio a) (Ico a b) :=
    disjoint_left.mpr fun _ h₀ h₁ ↦ h₀.not_ge h₁.1
  rw [he,measureReal_union hD measurableSet_Ico]
  ring

private theorem measureReal_univ_eq_Iio_one (M : FiniteMeasure ℝ)
    (hM : (M : Measure ℝ) (Ico 0 1)ᶜ = 0) :
    (M : Measure ℝ).real univ = (M : Measure ℝ).real (Iio 1) := by
  have hNull : (M : Measure ℝ) (Iio 1)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr fun t ht ↦ ht.2) hM
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with t ht
  simp [not_not.mp ht]

theorem tendsto_finiteMeasure_of_unitInterval_Iio
    {M : ℕ → FiniteMeasure ℝ} {Q : FiniteMeasure ℝ}
    (hM : ∀ n, (M n : Measure ℝ) (Ico 0 1)ᶜ = 0)
    (hQ : (Q : Measure ℝ) (Ico 0 1)ᶜ = 0)
    (hCDF : ∀ t ∈ Icc (0:ℝ) 1,
      Tendsto (fun n ↦ (M n : Measure ℝ).real (Iio t)) atTop (𝓝 ((Q : Measure ℝ).real (Iio t)))) :
    Tendsto M atTop (𝓝 Q) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := (Q : Measure ℝ).real univ+1
  have hC : 0 < C := by dsimp only [C]; linarith [measureReal_nonneg (μ := (Q : Measure ℝ)) (s := univ)]
  let η := ε/(4*C)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηC : η*C = ε/4 := by dsimp only [η]; field_simp
  obtain ⟨m,hm,hApprox⟩ := exists_unitGrid_integral_error_le f hη
  have hMr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hMassT : Tendsto (fun n ↦ (M n : Measure ℝ).real univ) atTop (𝓝 ((Q : Measure ℝ).real univ)) := by
    simpa only [measureReal_univ_eq_Iio_one Q hQ,measureReal_univ_eq_Iio_one (M _) (hM _)] using
      hCDF 1 ⟨zero_le_one,le_rfl⟩
  have hMass : ∀ᶠ n in atTop, (M n : Measure ℝ).real univ < C :=
    (tendsto_order.mp hMassT).2 C (by dsimp only [C]; linarith)
  have hCell (j : ℕ) (hj : j ∈ Finset.range m) :
      Tendsto (fun n ↦ (M n : Measure ℝ).real (unitGridCell m j)) atTop
        (𝓝 ((Q : Measure ℝ).real (unitGridCell m j))) := by
    have hj' : j < m := Finset.mem_range.mp hj
    have hA : (j:ℝ)/m ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hMr.le,(div_le_one hMr).mpr (by exact_mod_cast hj'.le)⟩
    have hB : ((j+1:ℕ):ℝ)/m ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hMr.le,(div_le_one hMr).mpr (by exact_mod_cast (Nat.succ_le_of_lt hj'))⟩
    have hab : (j:ℝ)/m ≤ ((j+1:ℕ):ℝ)/m :=
      div_le_div_of_nonneg_right (by exact_mod_cast j.le_succ) hMr.le
    simp only [unitGridCell,measureReal_Ico_eq_sub_Iio _ hab]
    exact (hCDF _ hB).sub (hCDF _ hA)
  let R (μ : FiniteMeasure ℝ) := ∑ j ∈ Finset.range m, (μ : Measure ℝ).real (unitGridCell m j)*f ((j:ℝ)/m)
  have hR : Tendsto (fun n ↦ R (M n)) atTop (𝓝 (R Q)) :=
    tendsto_finsetSum (Finset.range m) fun j hj ↦ (hCell j hj).mul_const (f ((j:ℝ)/m))
  filter_upwards [hMass,Metric.tendsto_nhds.mp hR (ε/2) (by positivity)] with n hn hNear
  let x := ∫ t, f t ∂(M n : Measure ℝ)
  let a := R (M n)
  let b := R Q
  let y := ∫ t, f t ∂(Q : Measure ℝ)
  have hX : |x-a| ≤ ε/4 :=
    (hApprox (M n) (hM n)).trans ((mul_le_mul_of_nonneg_left hn.le hη.le).trans_eq hηC)
  have hY : |b-y| ≤ ε/4 := by
    rw [abs_sub_comm]
    exact (hApprox Q hQ).trans ((mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) hη.le).trans_eq hηC)
  change dist a b < ε/2 at hNear
  rw [Real.dist_eq] at hNear
  change dist x y < ε
  rw [Real.dist_eq]
  linarith only [hX,hY,hNear,abs_sub_le x a y,abs_sub_le a b y]

end NHBandPoisson
