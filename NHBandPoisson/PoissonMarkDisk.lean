module

public import NHBandPoisson.PoissonMarkLoss

/-! Average the mark test over all eigenvalues in the observation disk
and pull this measurable upper bound back along each path restriction. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Matrix Classical

namespace NHBandPoisson

variable {W L l : ℕ}

def poissonMarkDiskCost (core : Finset (Site W l)) (a b : ℝ) (z : ℂ) (r : ℝ)
    (Q : BandMatrix W l) : ℝ≥0∞ :=
  ∑ j,(openSpectralDiskEvent z r).indicator (poissonMarkLoss core a b) (Q,j)

theorem measurable_poissonMarkDiskCost (core : Finset (Site W l)) (a b : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (poissonMarkDiskCost core a b z r) :=
  Finset.measurable_fun_sum _ fun _ _ ↦
    ((measurable_poissonMarkLoss core a b).indicator
      (measurableSet_poissonSampleDisk z r)).comp (measurable_id.prodMk measurable_const)

theorem ae_poissonBadLoss_le_diskCost (hW : 0<W) (core : Finset (Site W l))
    {a b t : ℝ} (ha : 0<a) (ht : 0<t) (z : ℂ) (R : ℝ) :
    ∀ᵐ Q ∂openMatrixLaw W l,
      poissonBadLoss (fun j ↦ (t:ℂ)*(orderedEigenvalues Q j-z)) R
        (fun j ↦ PoissonGoodRoot Q core (orderedEigenvalues Q j) (min a b))≤
        poissonMarkDiskCost core a b z (R/t) Q := by
  have hΓ : ∀ᵐ Q ∂openMatrixLaw W l,∀ j,openSpectralAggregateRowMark (Q,j)≠0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (ae_openSpectralAggregateRowMark_ne_zero_ne_top (ℓ:=l) hW)] with Q h j
    exact (Measure.ae_count_iff.mp h j).1
  filter_upwards [ae_openCharpoly_separable (ℓ:=l) hW,
    ae_openCharpoly_coprime_principalMinors (ℓ:=l) hW,hΓ] with Q hSep hCop hΓ'
  unfold poissonBadLoss poissonMarkDiskCost
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h
  · have hD : (Q,j)∈openSpectralDiskEvent z (R/t) := by
      have hx : (t:ℂ)*(orderedEigenvalues Q j-z)∈ball 0 R :=
        mem_ball.mpr (by rw [dist_zero_right]; exact h.1)
      rw [unfoldedPoint_mem_ball_iff ht,zero_div,add_zero] at hx
      exact hx
    rw [indicator_of_mem hD]
    by_contra! hlt
    apply h.2
    refine poissonMarkLoss_lt_one_good core (Q,j) ha hSep ?_ (hΓ' j) hlt
    intro i _
    exact (eval_principalMinor_charpoly_ne_zero_iff Q i _).mp
      ((mem_boxSpectralRegularSet_orderedEigenvalues Q hSep hCop j).2.2 i)
  · exact bot_le

set_option maxHeartbeats 1400000 in
theorem lintegral_poissonMarkDiskCost_le (core : Finset (Site W l))
    {δ C a b κ η : ℝ} {M : ℕ} (ha : 0<a) (hC : 0≤C) (hκ : 0≤κ) (hη : 0≤η)
    (hMoment : OpenSecondInverseMarkBound δ C M)
    (hW : 0<W) (hl : 0<l) (hlM : M≤l) {z : ℂ} {r : ℝ} (hB : ball z r⊆bulk δ)
    (hRim : (coreᶜ.card:ℝ)≤κ*((W*l:ℕ):ℝ))
    (hTail : (∫⁻ p in openSpectralDiskEvent z r,poissonDerivativeShare p b
      ∂openSpectralCountingLaw W l)≤ENNReal.ofReal (η*((W*l:ℕ):ℝ))*volume (ball z r)) :
    (∫⁻ Q,poissonMarkDiskCost core a b z r Q ∂openMatrixLaw W l)≤
      ENNReal.ofReal ((a*C+2/a*κ*(1/Real.pi)+2*η)*((W*l:ℕ):ℝ))*volume (ball z r) := by
  let n := ((W*l:ℕ):ℝ)
  have hn : 0≤n := Nat.cast_nonneg _
  let rim (p : OpenSpectralSample W l) := ENNReal.ofReal (∑ i∈coreᶜ,poissonSampleMark p i)
  have hm : Measurable rim := ENNReal.measurable_ofReal.comp
    (Finset.measurable_fun_sum _ fun i _ ↦ measurable_poissonSampleMark i)
  have h₁ := lintegral_poissonSample_inverse_le hC hMoment hW hl hlM hB
  have h₂ := lintegral_poissonRimMark_le hW coreᶜ z r
  have hcard : (coreᶜ.card:ℝ≥0∞)≤ENNReal.ofReal (κ*n) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hRim
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_right hcard bot_le)
  unfold poissonMarkDiskCost
  rw [← lintegral_poissonSampleDisk z r (measurable_poissonMarkLoss core a b)]
  unfold poissonMarkLoss
  have hmf : Measurable (fun p : OpenSpectralSample W l ↦ ENNReal.ofReal 2*poissonDerivativeShare p b) :=
    measurable_const.mul (measurable_poissonDerivativeShare b)
  have hmr : Measurable (fun p ↦ ENNReal.ofReal (2/a)*rim p) := measurable_const.mul hm
  rw [lintegral_add_right _ hmf,lintegral_add_right _ hmr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ bot_le)
    (mul_le_mul_of_nonneg_left h₂' bot_le)) (mul_le_mul_of_nonneg_left hTail bot_le)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc (ENNReal.ofReal (κ*n)),← mul_assoc (ENNReal.ofReal (2/a)),
      ← mul_assoc (ENNReal.ofReal 2),← add_mul,← add_mul,
      ← ENNReal.ofReal_mul ha.le,← ENNReal.ofReal_mul (show 0≤κ*n by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold n
  congr 2
  ring

set_option maxHeartbeats 1200000 in
theorem lintegral_poissonCut_bad_le (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (hW : 0<W)
    {a b t : ℝ} (ha : 0<a) (ht : 0<t) (z : ℂ) (R : ℝ) :
    (∫⁻ A,poissonBadLoss (P.unfoldedRingLeafEigenvalues t z A)
      R (poissonCutGood P core A (min a b)) ∂matrixLaw W L)≤
      ∑ j,∫⁻ Q,poissonMarkDiskCost (core j) a b z (R/t) Q ∂openMatrixLaw W (P.leafLength j) := by
  let T (j : P.Leaf) (A : BandMatrix W L) := P.leafMatrix (cutPeriodicWrap A) j
  have hT (j : P.Leaf) : MeasurePreserving (T j) (matrixLaw W L) (openMatrixLaw W (P.leafLength j)) :=
    (measurePreserving_eval (μ:=fun j ↦ openMatrixLaw W (P.leafLength j)) j).comp
      (P.measurePreserving_ringLeafMatrix W)
  let F (j : P.Leaf) := poissonMarkDiskCost (core j) a b z (R/t)
  have hm (j : P.Leaf) : Measurable (F j) := measurable_poissonMarkDiskCost _ _ _ _ _
  have hh (j : P.Leaf) : Measurable (fun A ↦ F j (T j A)) := (hm j).comp (hT j).measurable
  refine le_trans (b:=∫⁻ A,∑ j,F j (T j A) ∂matrixLaw W L) ?_ ?_
  · apply lintegral_mono_ae
    have hA (j : P.Leaf) := (hT j).quasiMeasurePreserving.ae
      (ae_poissonBadLoss_le_diskCost (b:=b) hW (core j) ha ht z R)
    filter_upwards [ae_all_iff.mpr hA] with A h
    unfold poissonBadLoss
    rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun j _ ↦ h j
  · rw [lintegral_finsetSum _ fun j _ ↦ hh j]
    exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ (hT j).lintegral_comp (hm j))

end NHBandPoisson
