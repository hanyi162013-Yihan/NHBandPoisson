module

public import NHBandPoisson.BarycenterBorelRectangleCountVariation

/-! Conditioning on a fixed count controls the error from replacing
spectral sides by area approximations. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal symmDiff

namespace NHBandPoisson

theorem integral_normalized_restrict_windowCount_le
    {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) {E : Set (BandMatrix W L)} (hE : 0<μ.real E)
    {U : Set ℂ} (hU : MeasurableSet U) :
    (∫ A,(scaledBandWindowCount s z U A:ℝ) ∂normalizeMeasureOr μ (μ.restrict E))≤
      (∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ)/μ.real E := by
  have he : μ E≠0 := fun hz ↦ hE.ne' (by simp [measureReal_def,hz])
  rw [normalizeMeasureOr,Measure.restrict_apply_univ,ite_eq_right he,ProbabilityTheory.cond,
    Measure.restrict_univ,Measure.restrict_apply_univ,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  exact setIntegral_le_integral (integrable_scaledBandWindowCount_real μ s z hU)
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)

private theorem measureReal_cond_le_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) {U : Set Ω} (hU : MeasurableSet U) :
    (cond μ E).real U≤μ.real U/μ.real E := by
  rw [measureReal_def,cond_apply' hU,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ U)
    (measure_mono inter_subset_right)) (inv_nonneg.mpr measureReal_nonneg)

variable {I : Type*} [Fintype I]

theorem abs_fixedBarycenterRectangleCounts_sub_le
    {B : Set ℂ} (hBb : Bornology.IsBounded B) (hArea : 0<volume.real B) (m : ℕ)
    (b : I→Bool) {S C : I→Set ℂ} (hS : ∀ i,MeasurableSet (S i)) (hC : ∀ i,MeasurableSet (C i))
    {T : I→Set ℝ} (hT : ∀ i,MeasurableSet (T i)) (D : Set (I→ℕ))
    (hEb : Bornology.IsBounded (⋃ i,S i∆C i)) :
    let ρ := Measure.infinitePi (fun _ : ℕ ↦ (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ)))
    |(ρ.map (fun x i ↦ barycenterPoissonCount (barycenterRectangle (b i) (S i) (T i)) (m,x))).real D-
      (ρ.map (fun x i ↦ barycenterPoissonCount (barycenterRectangle (b i) (C i) (T i)) (m,x))).real D|≤
      volume.real (⋃ i,S i∆C i)/(poissonMeasure (volume B).toNNReal).real {m} := by
  intro ρ
  let σ := (volume : Measure ℂ).restrict B
  let r := FinitePlanarPoisson.rate σ
  let ν := (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))
  let Q := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
  let E : Set (PoissonIIDSample (ℂ×ℝ)) := {p | p.1=m}
  let P := cond Q E
  let U := ⋃ i,S i∆C i
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun i ↦ (hS i).symmDiff (hC i))
  have hr : r=(volume B).toNNReal := by
    unfold r FinitePlanarPoisson.rate σ
    rw [Measure.restrict_apply_univ]
  have hr₀ : 0<r := by
    rw [hr]
    exact hArea
  have hQ : Q.real E=(poissonMeasure (volume B).toNNReal).real {m} := by
    change (poissonIIDLaw r ν).real {p | p.1=m}=_
    rw [poissonIIDLaw_real_fst_atom,hr]
  have hQ₀ : Q E≠0 := by
    intro hz
    have hPos := poissonMeasure_real_singleton_pos m hr₀
    rw [hr] at hPos
    exact hPos.ne' (hQ.symm.trans (by simp [measureReal_def,hz]))
  let : IsProbabilityMeasure P := cond_isProbabilityMeasure hQ₀
  have hP : P=ρ.map (Prod.mk m) := by
    change cond (poissonIIDLaw r ν) {p | p.1=m}=ρ.map (Prod.mk m)
    rw [cond_poissonIIDLaw_fst_atom r ν m hr₀,Measure.dirac_prod]
  let F (p : PoissonIIDSample (ℂ×ℝ)) (i : I) := barycenterPoissonCount (barycenterRectangle (b i) (S i) (T i)) p
  let G (p : PoissonIIDSample (ℂ×ℝ)) (i : I) := barycenterPoissonCount (barycenterRectangle (b i) (C i) (T i)) p
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_barycenterPoissonCount
    (measurableSet_barycenterRectangle (b i) (hS i) (hT i))
  have hG : Measurable G := Measurable.of_eval fun i ↦ measurable_barycenterPoissonCount
    (measurableSet_barycenterRectangle (b i) (hC i) (hT i))
  have hMap {H : PoissonIIDSample (ℂ×ℝ)→I→ℕ} (hH : Measurable H) :
      P.map H=ρ.map (fun x ↦ H (m,x)) := by
    rw [hP]
    have hMk : Measurable (Prod.mk m : (ℕ→ℂ×ℝ)→PoissonIIDSample (ℂ×ℝ)) :=
      measurable_const.prodMk measurable_id
    exact Measure.map_map hH hMk
  change |(ρ.map (fun x ↦ F (m,x))).real D-(ρ.map (fun x ↦ G (m,x))).real D|≤_
  rw [← hMap hF,← hMap hG,← hQ]
  refine (abs_poissonIIDBarycenterRectangleCounts_sub_le_hits P b hS hC hT D).trans ?_
  have hHit : MeasurableSet (poissonIIDHits (Prod.fst ⁻¹' U : Set (ℂ×ℝ))) :=
    measurableSet_poissonIIDHits (measurable_fst hU)
  exact (measureReal_cond_le_div Q E hHit).trans (div_le_div_of_nonneg_right
    (boundedWindowBarycenterPoissonSampleLaw_real_spectralHits_le hBb hU hEb) measureReal_nonneg)

end NHBandPoisson
