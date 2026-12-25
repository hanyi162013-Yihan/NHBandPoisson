module

public import NHBandPoisson.BandWindowConfiguration

/-! Area approximation of a window changes the Poisson position law
by at most the area of the symmetric difference. For a matrix it
changes bounded observables by at most the expected count there. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem scaledBandWindowConfiguration_eq_of_symmDiffCount_zero {W L : ℕ} (s : ℝ) (z : ℂ)
    {B D : Set ℂ} (hB : MeasurableSet B) (hD : MeasurableSet D)
    (A : BandMatrix W L) (hZero : scaledBandWindowCount s z (B∆D) A=0) :
    scaledBandWindowConfiguration s z B A=scaledBandWindowConfiguration s z D A := by
  let x := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  have hMass : (ofFinite x).measure (B∆D)=0 := by
    rw [measure_ofFinite_eq_windowCount x (hB.symmDiff hD)]
    change ((scaledBandWindowCount s z (B∆D) A:ℕ):ℝ≥0∞)=0
    rw [hZero,Nat.cast_zero]
  have hEq : B=ᵐ[(ofFinite x).measure] D := measure_symmDiff_eq_zero_iff.mp hMass
  apply ext_measure
  change (configuration (windowState B x)).measure=(configuration (windowState D x)).measure
  rw [measure_configuration_windowState_eq_restrict B hB,measure_configuration_windowState_eq_restrict D hD,
    Measure.restrict_congr_set hEq]

theorem abs_integral_scaledBandWindowObservable_sub_le_expectedSymmDiff {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {B D : Set ℂ} (hB : MeasurableSet B) (hD : MeasurableSet D)
    {F : PlanarVagueMeasure→ℝ} (hF : Measurable F) (hBound : ∀ p,F p∈Icc (0:ℝ) 1) :
    |(∫ A,F (scaledBandWindowConfiguration s z B A) ∂μ)-
      (∫ A,F (scaledBandWindowConfiguration s z D A) ∂μ)|≤
      ∫ A,(scaledBandWindowCount s z (B∆D) A:ℝ) ∂μ := by
  have hInt {U : Set ℂ} (hU : MeasurableSet U) :
      Integrable (fun A ↦ F (scaledBandWindowConfiguration s z U A)) μ :=
    Integrable.of_bound (hF.comp (measurable_scaledBandWindowConfiguration s z hU)).aestronglyMeasurable 1
      (ae_of_all _ fun A ↦ by rw [Real.norm_of_nonneg (hBound _).1]; exact (hBound _).2)
  rw [← integral_sub (hInt hB) (hInt hD),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable_scaledBandWindowCount_real μ s z (hB.symmDiff hD))
  apply ae_of_all
  intro A
  by_cases h : scaledBandWindowCount s z (B∆D) A=0
  · rw [scaledBandWindowConfiguration_eq_of_symmDiffCount_zero s z hB hD A h,sub_self,norm_zero,h,Nat.cast_zero]
  · have hOne : 1≤(scaledBandWindowCount s z (B∆D) A:ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    refine le_trans ?_ hOne
    rw [Real.norm_eq_abs,abs_le]
    have hx := hBound (scaledBandWindowConfiguration s z B A)
    have hy := hBound (scaledBandWindowConfiguration s z D A)
    exact ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

set_option maxHeartbeats 1500000 in
theorem abs_windowLaw_measureReal_sub_le_symmDiff {B D : Set ℂ}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hBb : Bornology.IsBounded B) (hDb : Bornology.IsBounded D)
    (S : Set PlanarVagueMeasure) (hS : MeasurableSet S) :
    |(windowLaw B hBb:Measure PlanarVagueMeasure).real S-
      (windowLaw D hDb:Measure PlanarVagueMeasure).real S|≤volume.real (B∆D) := by
  let ρ := (volume:Measure ℂ).restrict B
  let τ := (volume:Measure ℂ).restrict D
  let κ := (volume:Measure ℂ).restrict (B∩D)
  have hBFin := (boundedWindow_volume_lt_top hBb).ne
  have hDFin := (boundedWindow_volume_lt_top hDb).ne
  let : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hBFin
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hDFin
  let : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset inter_subset_left hBFin)
  have hρ : κ≤ρ := Measure.restrict_mono_set volume inter_subset_left
  have hτ : κ≤τ := Measure.restrict_mono_set volume inter_subset_right
  have he {U : Set ℂ} : (((volume:Measure ℂ).restrict U) univ).toReal=volume.real U := by
    rw [Measure.restrict_apply_univ]
    rfl
  have hErrB := abs_law_measureReal_sub_le_of_intensity_le hρ S hS
  have hErrD := abs_law_measureReal_sub_le_of_intensity_le hτ S hS
  change _≤(((volume:Measure ℂ).restrict B) univ).toReal-
    (((volume:Measure ℂ).restrict (B∩D)) univ).toReal at hErrB
  change _≤(((volume:Measure ℂ).restrict D) univ).toReal-
    (((volume:Measure ℂ).restrict (B∩D)) univ).toReal at hErrD
  rw [he,he] at hErrB hErrD
  have hBpart : volume.real B-volume.real (B∩D)=volume.real (B\D) := by
    linarith only [measureReal_inter_add_sdiff (μ:=volume) (s:=B) hD hBFin]
  have hDpart : volume.real D-volume.real (B∩D)=volume.real (D\B) := by
    rw [inter_comm]
    linarith only [measureReal_inter_add_sdiff (μ:=volume) (s:=D) hB hDFin]
  rw [hBpart] at hErrB
  rw [hDpart,abs_sub_comm] at hErrD
  have hDis : Disjoint (B\D) (D\B) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 hy.1
  have hDiff : volume.real (B∆D)=volume.real (B\D)+volume.real (D\B) := by
    rw [Set.symmDiff_def,measureReal_union hDis (hD.diff hB)
      (measure_ne_top_of_subset sdiff_subset hBFin) (measure_ne_top_of_subset sdiff_subset hDFin)]
  change |(law ρ:Measure PlanarVagueMeasure).real S-(law τ:Measure PlanarVagueMeasure).real S|≤_
  rw [hDiff]
  exact (abs_sub_le _ ((law κ:Measure PlanarVagueMeasure).real S) _).trans (add_le_add hErrB hErrD)

theorem abs_integral_windowLaw_sub_le_symmDiff {B D : Set ℂ}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hBb : Bornology.IsBounded B) (hDb : Bornology.IsBounded D)
    {F : PlanarVagueMeasure→ℝ} (hF : Measurable F) (hBound : ∀ p,F p∈Icc (0:ℝ) 1) :
    |(∫ p,F p ∂windowLaw B hBb)-(∫ p,F p ∂windowLaw D hDb)|≤volume.real (B∆D) :=
  abs_integral_sub_le_of_probabilityVariation
    (fun S hS ↦ abs_windowLaw_measureReal_sub_le_symmDiff hB hD hBb hDb S hS) hF hBound

end NHBandPoisson
