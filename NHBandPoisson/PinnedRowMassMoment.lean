module

public import NHBandPoisson.PinnedResolventRatioDecay
public import NHBandPoisson.BoxMarkedRadialMass
public import NHBandPoisson.GaussianPinnedLeftCandidate
public import NHBandPoisson.GaussianRowNoiseMoment
public import Mathlib.Analysis.MeanInequalitiesPow

/-! A uniform fractional moment for the neighborhood mass at one pin,
and a lower bound for the probability it is bounded. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem rpow_finset_sum_le {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ j, 0≤v j) {p : ℝ} (hp : 0<p) (hp' : p≤1) :
    (∑ j ∈ s, v j)^p≤∑ j ∈ s, (v j)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | insert j t hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (Real.rpow_add_le_add_rpow (hv j) (Finset.sum_nonneg (fun i _ ↦ hv i)) hp.le hp').trans
      (add_le_add le_rfl ih)

variable {W ℓ : ℕ}

noncomputable def pinnedExteriorRowMass (i : Site W ℓ) (z : ℂ)
    (x : BoxRowExterior (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) i → ℂ) : ℝ :=
  let A := assembleBoxRowExterior (fun p ↦ Adjacent p.1.1 p.2.1) i x
  ∑ j : AdjacentRowColumns Adjacent i, ‖pinnedRowCandidate A z i j.val‖^2

theorem measurable_pinnedExteriorRowMass (i : Site W ℓ) (z : ℂ) :
    Measurable (pinnedExteriorRowMass i z) := by
  let A := assembleBoxRowExterior (fun p ↦ Adjacent p.1.1 p.2.1) i
  have hA := (continuous_assembleBoxRowExterior (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) i).measurable
  have hV := (measurable_pinnedRowCandidate_joint i).comp (hA.prodMk (measurable_const (a := z)))
  exact Finset.measurable_fun_sum _ (fun j _ ↦ (((measurable_pi_apply j.val).comp hV).norm).pow_const 2)

theorem one_le_pinnedExteriorRowMass (i : Site W ℓ) (z : ℂ)
    (x : BoxRowExterior (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) i → ℂ) :
    1≤pinnedExteriorRowMass i z x := by
  let a : AdjacentRowColumns Adjacent i := ⟨i,Or.inl rfl⟩
  unfold pinnedExteriorRowMass
  refine le_trans ?_ (Finset.single_le_sum (f := fun j : AdjacentRowColumns Adjacent i ↦
    ‖pinnedRowCandidate (assembleBoxRowExterior (fun p ↦ Adjacent p.1.1 p.2.1) i x) z i j.val‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
  simp [a,pinnedRowCandidate_at_pin]

set_option maxHeartbeats 1000000 in
theorem exists_pinnedExteriorRowMass_moment {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ p : ℝ, 0<p ∧ ∃ C : ℝ, 0<C ∧ ∀ W : ℕ, 0<W → ∀ m : ℕ,
      ∀ (i : Site W (m+3)) (z : ℂ), z∈bulk δ →
        (∫⁻ x, ENNReal.ofReal ((pinnedExteriorRowMass i z x)^p)
          ∂Measure.pi (fun _ ↦ entryLaw W))≤ENNReal.ofReal (C*(W:ℝ)^41) := by
  obtain ⟨p,hp,hp',C,hC,c,hc,hBound⟩ := exists_pinnedResolventRatio_spatialDecay_allWidths hδ hδ'
  refine ⟨p,hp,4*C,by positivity,?_⟩
  intro W hW m i z hz
  letI : NeZero ((m+3)*W) := ⟨(Nat.mul_pos (by omega) hW).ne'⟩
  let P : BoxEntrySupport W (m+3) := fun p ↦ Adjacent p.1.1 p.2.1
  let μ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let A := assembleBoxRowExterior P i
  let F (j : AdjacentRowColumns Adjacent i) (x : BoxRowExterior P i → ℂ) :=
    scalarSquarePower p (pinnedRowCandidate (A x) z i j.val)
  have hF (j : AdjacentRowColumns Adjacent i) : Measurable (F j) :=
    (measurable_scalarSquarePower p).comp (((measurable_pinnedRowCandidate_joint i).comp
      ((continuous_assembleBoxRowExterior P i).measurable.prodMk measurable_const)).eval (a := j.val))
  have hEach (j : AdjacentRowColumns Adjacent i) : (∫⁻ x, F j x ∂μ)≤ENNReal.ofReal (C*(W:ℝ)^40) := by
    let T (B : BandMatrix W (m+3)) := scalarSquarePower p (pinnedRowCandidate B z i j.val)
    have hT : Measurable T := (measurable_scalarSquarePower p).comp
      (((measurable_pinnedRowCandidate_joint i).comp (measurable_id.prodMk measurable_const)).eval (a := j.val))
    have hEq : (∫⁻ x, F j x ∂μ)=∫⁻ B, T B ∂matrixLaw W (m+3) := by
      rw [matrixLaw_eq_map_splitBoxRow W (m+3) i,
        lintegral_map hT (continuous_assembleSplitBoxRow P i).measurable]
      have hE (q : (BoxRowExterior P i → ℂ) × (BoxRowColumns P i → ℂ)) :
          T (assembleSplitBoxRow P i q)=F j q.1 := by
        unfold T F
        rw [assembleSplitBoxRow,pinnedRowCandidate_addGaussianRow]
      simp_rw [hE]
      let L (q : (BoxRowExterior P i → ℂ) × (BoxRowColumns P i → ℂ)) := F j q.1
      have hL : Measurable L := (hF j).comp measurable_fst
      change _=∫⁻ q, L q ∂μ.prod ν
      rw [lintegral_prod _ hL.aemeasurable]
      simp [L,ν]
    rw [hEq]
    have hAe : ∀ᵐ B ∂matrixLaw W (m+3), T B=scalarSquarePower p (pinnedResolventColumnRatio z i j.val B) := by
      filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero hW z i,
        ae_ring_deletedBlock_det_ne_zero hW z i.1] with B hMinor hDet
      unfold T pinnedResolventColumnRatio
      rw [resolvent_entry_div_diagonal_eq_pinnedRowCandidate _ _ _ _ hMinor hDet.1]
    rw [lintegral_congr_ae hAe]
    refine le_trans (lintegral_mono fun _ ↦ le_self_add)
      ((hBound W hW z hz).2 m i j.val |>.trans ?_)
    have hExp : Real.exp (-c*cyclicSiteDistance j.val i/(W:ℝ)^2)≤1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by positivity)) (sq_nonneg _))
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hExp (by positivity : 0≤C*(W:ℝ)^40)).trans_eq (mul_one _))
  have hCard : Fintype.card (AdjacentRowColumns Adjacent i)≤4*W := by
    have H := card_boxRowColumns_le_of_neighbors Adjacent i (card_ring_minorBlockNeighbors_le_two i.1)
    change Fintype.card (AdjacentRowColumns Adjacent i)≤3*W+1 at H
    omega
  calc
    _ ≤ ∫⁻ x, ∑ j, F j x ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal ((∑ j : AdjacentRowColumns Adjacent i, ‖pinnedRowCandidate (A x) z i j.val‖^2)^p)≤
        ∑ j : AdjacentRowColumns Adjacent i, ENNReal.ofReal ((‖pinnedRowCandidate (A x) z i j.val‖^2)^p)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (rpow_finset_sum_le _ _ (fun _ ↦ sq_nonneg _) hp (by linarith))
    _ ≤ ∑ _ : AdjacentRowColumns Adjacent i, ENNReal.ofReal (C*(W:ℝ)^40) := by
      rw [lintegral_finsetSum _ (fun j _ ↦ hF j)]
      exact Finset.sum_le_sum fun _ _ ↦ hEach _
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      refine (mul_le_mul' (show (Fintype.card (AdjacentRowColumns Adjacent i):ℝ≥0∞)≤((4*W:ℕ):ℝ≥0∞) by exact_mod_cast hCard) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      ring

theorem half_le_measure_mass_le_of_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Measurable F)
    {p M R : ℝ} (hp : 0<p) (hR : 0<R) (hM : 2*M≤R^p)
    (hMoment : (∫⁻ x, ENNReal.ofReal ((F x)^p) ∂μ)≤ENNReal.ofReal M) :
    ENNReal.ofReal (1/2:ℝ)≤μ {x | F x≤R} := by
  let S : Set Ω := {x | F x≤R}
  have hS : MeasurableSet S := measurableSet_le hF measurable_const
  let T (x : Ω) := ENNReal.ofReal ((F x)^p)
  have hT : Measurable T := ENNReal.measurable_ofReal.comp (hF.pow_const _)
  have hRp : 0<R^p := Real.rpow_pos_of_pos hR _
  let r := ENNReal.ofReal (R^p)
  have hr : r≠0 := (ENNReal.ofReal_pos.mpr hRp).ne'
  have hr' : r≠⊤ := ENNReal.ofReal_ne_top
  have h : μ (Sᶜ)≤ENNReal.ofReal M/r := by
    refine (measure_mono (t := {x | r≤T x}) ?_).trans
      ((meas_ge_le_lintegral_div hT.aemeasurable hr hr').trans (mul_le_mul' hMoment le_rfl))
    intro x hx
    have hx' : R≤F x := le_of_lt (lt_of_not_ge hx)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR.le hx' hp.le)
  let t := ENNReal.ofReal (1/2:ℝ)
  have hOut : μ (Sᶜ)≤t := by
    apply h.trans
    rw [← ENNReal.ofReal_div_of_pos hRp]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hRp).mpr (by linarith))
  have hEq : μ S+μ (Sᶜ)=1 := by rw [← measure_union disjoint_compl_right hS.compl,Set.union_compl_self,measure_univ]
  have ht : t+t=1 := by
    unfold t
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hSum : t+t≤μ S+t := ht.le.trans (hEq.ge.trans (add_le_add le_rfl hOut))
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hSum

end NHBandPoisson
