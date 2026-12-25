module

public import NHBandPoisson.WeightedMarkRemoval
public import NHBandPoisson.OpenBoxPoissonErrors
public import NHBandPoisson.OpenPencilLogMoment
public import NHBandPoisson.GaussianPinnedSpectralRegularity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Remove the sum of the Gaussian row marks from the multiple-hit count. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev OpenSpectralSample (W ℓ : ℕ) := BandMatrix W ℓ × Fin (Fintype.card (Site W ℓ))

noncomputable def openSpectralCountingLaw (W ℓ : ℕ) : Measure (OpenSpectralSample W ℓ) :=
  (openMatrixLaw W ℓ).prod Measure.count

noncomputable def openSpectralAggregateRowMark (p : OpenSpectralSample W ℓ) : ℝ≥0∞ :=
  ∑ i : Site W ℓ, gaussianRowSpectralMark W p.1 (orderedEigenvalues p.1 p.2) i
    (Function.Embedding.subtype (fun j ↦ OpenAdjacent i.1 j.1))

def openSpectralDiskEvent (z : ℂ) (r : ℝ) : Set (OpenSpectralSample W ℓ) :=
  {p | orderedEigenvalues p.1 p.2∈ball z r}

def openSpectralDiskMultipleHitEvent (z : ℂ) (r : ℝ) : Set (OpenSpectralSample W ℓ) :=
  {p | orderedEigenvalues p.1 p.2∈ball z r ∧ 2≤eigenvalueCountIn p.1 (ball z r)}

private theorem measurable_sampleOrderedEigenvalue :
    Measurable (fun p : OpenSpectralSample W ℓ ↦ orderedEigenvalues p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro j
  exact measurable_orderedEigenvalues.eval (a := j)

theorem measurable_openSpectralAggregateRowMark :
    Measurable (openSpectralAggregateRowMark (W := W) (ℓ := ℓ)) := by
  let F (p : OpenSpectralSample W ℓ) : BandMatrix W ℓ × ℂ :=
    (p.1, orderedEigenvalues p.1 p.2)
  have hF : Measurable F := measurable_fst.prodMk measurable_sampleOrderedEigenvalue
  apply Finset.measurable_fun_sum
  intro i _
  let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
  change Measurable ((fun q : BandMatrix W ℓ × ℂ ↦ gaussianRowSpectralMark W q.1 q.2 i e) ∘ F)
  exact (measurable_gaussianRowSpectralMark i e).comp hF

theorem measurableSet_openSpectralDiskMultipleHitEvent (z : ℂ) (r : ℝ) :
    MeasurableSet (openSpectralDiskMultipleHitEvent (W := W) (ℓ := ℓ) z r) := by
  have hZ : MeasurableSet {p : OpenSpectralSample W ℓ | orderedEigenvalues p.1 p.2 ∈ ball z r} :=
    measurable_sampleOrderedEigenvalue measurableSet_ball
  have hC := measurable_eigenvalueCountIn_real (W := W) (ℓ := ℓ) (S := ball z r) measurableSet_ball
  have hm : Measurable (fun p : OpenSpectralSample W ℓ ↦ (eigenvalueCountIn p.1 (ball z r):ℝ)) :=
    hC.comp measurable_fst
  have hD : MeasurableSet {p : OpenSpectralSample W ℓ | (2:ℝ)≤(eigenvalueCountIn p.1 (ball z r):ℝ)} :=
    measurableSet_le measurable_const hm
  have hEq : {p : OpenSpectralSample W ℓ | (2:ℝ)≤(eigenvalueCountIn p.1 (ball z r):ℝ)} =
      {p : OpenSpectralSample W ℓ | 2≤eigenvalueCountIn p.1 (ball z r)} := by
    ext p
    change ((2:ℝ)≤(eigenvalueCountIn p.1 (ball z r):ℝ)) ↔ (2≤eigenvalueCountIn p.1 (ball z r))
    exact_mod_cast (Iff.rfl : (2≤eigenvalueCountIn p.1 (ball z r)) ↔ _)
  have hD' : MeasurableSet {p : OpenSpectralSample W ℓ | 2≤eigenvalueCountIn p.1 (ball z r)} :=
    hEq ▸ hD
  exact hZ.inter hD'

private theorem openSpectralAggregateRowMark_ne_top (p : OpenSpectralSample W ℓ) :
    openSpectralAggregateRowMark p≠⊤ := by
  unfold openSpectralAggregateRowMark gaussianRowSpectralMark
  exact ENNReal.sum_ne_top.mpr (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem ae_openSpectralAggregateRowMark_ne_zero_ne_top (hW : 0<W) :
    ∀ᵐ p ∂openSpectralCountingLaw W ℓ, openSpectralAggregateRowMark p≠0 ∧ openSpectralAggregateRowMark p≠⊤ := by
  let μ := openMatrixLaw W ℓ
  let ν := (Measure.count : Measure (Fin (Fintype.card (Site W ℓ))))
  have hMeas : MeasurableSet {p : OpenSpectralSample W ℓ | openSpectralAggregateRowMark p≠0 ∧
      openSpectralAggregateRowMark p≠⊤} :=
    ((measurableSet_singleton 0).preimage measurable_openSpectralAggregateRowMark).compl.inter
      ((measurableSet_singleton ⊤).preimage measurable_openSpectralAggregateRowMark).compl
  apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
  filter_upwards [ae_openCharpoly_separable (ℓ := ℓ) hW,
    ae_openCharpoly_coprime_principalMinors (ℓ := ℓ) hW] with A hSep hC
  filter_upwards with j
  have hSite : Nonempty (Site W ℓ) := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt j.isLt)
  let i : Site W ℓ := Classical.choice hSite
  let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
  let z := orderedEigenvalues A j
  have hReg := mem_boxSpectralRegularSet_orderedEigenvalues A hSep hC j
  have hMinor : (principalMinor A i).charpoly.eval z≠0 := hReg.2.2 i
  have hDer : A.charpoly.derivative.eval z≠0 := by
    have hh := hSep.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := z)
      (by rw [Polynomial.eval₂_id]; exact hReg.2.1)
    simpa only [Polynomial.eval₂_id] using hh
  have hWeight : 0<pinDiagonalResidueWeight A i z := by
    unfold pinDiagonalResidueWeight
    exact sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hMinor hDer))
  let p : OpenRowColumns i := ⟨i,Or.inl rfl⟩
  have hPos : 0<gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z i e := by
    unfold gaussianRowSpectralVariance
    have h := gaussianRowActionVariance_pos (a := fun k : OpenRowColumns i ↦
      pinnedRowCandidate A z i (e k))
      (by positivity : 0<((6*(W:ℝ≥0))⁻¹)) ⟨p,by simp [p,e]⟩
    exact mul_pos (by norm_num) (by exact_mod_cast h)
  have hMark : 0<gaussianRowSpectralMark W A z i e := by
    unfold gaussianRowSpectralMark
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hWeight).ne'
      (ENNReal.ofReal_pos.mpr hPos).ne')
  refine ⟨(hMark.trans_le ?_).ne',openSpectralAggregateRowMark_ne_top (A,j)⟩
  let F (k : Site W ℓ) := gaussianRowSpectralMark W A z k
    (Function.Embedding.subtype (fun j ↦ OpenAdjacent k.1 j.1))
  change F i ≤ ∑ k, F k
  exact Finset.single_le_sum (f := F) (fun _ _ ↦ zero_le) (Finset.mem_univ i)

set_option maxHeartbeats 1400000 in
theorem openSpectralCountingLaw_multipleHitEvent (z : ℂ) (r : ℝ) :
    openSpectralCountingLaw W ℓ (openSpectralDiskMultipleHitEvent z r)=
      ENNReal.ofReal (expectedOpenDiskMultipleHit W ℓ z r) := by
  classical
  let μ := openMatrixLaw W ℓ
  let S := ball z r
  let E := openSpectralDiskMultipleHitEvent (W := W) (ℓ := ℓ) z r
  let K (A : BandMatrix W ℓ) := multipleHitCount (eigenvalueCountIn A S:ℝ)
  have hE : MeasurableSet E := measurableSet_openSpectralDiskMultipleHitEvent z r
  have hK : Measurable K := measurable_multipleHitCount.comp (measurable_eigenvalueCountIn_real measurableSet_ball)
  have hK₀ (A : BandMatrix W ℓ) : 0≤K A := by unfold K multipleHitCount; split_ifs <;> positivity
  have hKi : Integrable K μ := by
    apply Integrable.of_bound hK.aestronglyMeasurable (Fintype.card (Site W ℓ))
    filter_upwards [] with A
    rw [Real.norm_of_nonneg (hK₀ A)]
    unfold K multipleHitCount eigenvalueCountIn
    split_ifs
    · have hBound : eigenvalueCountIn A S ≤ Fintype.card (Site W ℓ) := by
        unfold eigenvalueCountIn
        exact (Finset.card_filter_le _ _).trans_eq (by simp)
      exact_mod_cast hBound
    · positivity
  change openSpectralCountingLaw W ℓ E=ENNReal.ofReal (∫ A, K A ∂μ)
  rw [ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall hK₀)]
  let ν : Measure (Fin (Fintype.card (Site W ℓ))) := Measure.count
  let F : OpenSpectralSample W ℓ → ℝ≥0∞ := E.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hE
  have hMass : (μ.prod ν) E = ∫⁻ A, ∫⁻ j, F (A,j) ∂ν ∂μ :=
    (lintegral_indicator_one hE).symm.trans (lintegral_prod F hF.aemeasurable)
  change (μ.prod ν) E = _
  rw [hMass]
  apply lintegral_congr
  intro A
  rw [lintegral_count,tsum_fintype]
  change (∑ j, E.indicator (fun _ ↦ (1:ℝ≥0∞)) (A,j))=_
  by_cases hN : 2≤eigenvalueCountIn A S
  · have hR : (2:ℝ)≤(eigenvalueCountIn A S:ℝ) := by exact_mod_cast hN
    have hMember (j : Fin (Fintype.card (Site W ℓ))) : (A,j)∈E ↔ orderedEigenvalues A j∈S :=
      and_iff_left hN
    simp only [indicator_apply,hMember,K,multipleHitCount,if_pos hR,ENNReal.ofReal_natCast]
    rw [← Finset.sum_filter]
    simp [eigenvalueCountIn,S]
  · have hR : ¬ (2:ℝ)≤(eigenvalueCountIn A S:ℝ) := by exact_mod_cast hN
    have hMember (j : Fin (Fintype.card (Site W ℓ))) : (A,j)∉E := fun h ↦ hN h.2
    simp only [indicator_of_notMem (hMember _),Finset.sum_const_zero,K,multipleHitCount,if_neg hR,ENNReal.ofReal_zero]

theorem ofReal_expectedOpenDiskMultipleHit_le_marked_moments (hW : 0<W) (z : ℂ) (r : ℝ) :
    let μ := openSpectralCountingLaw W ℓ
    let U := openSpectralDiskEvent (W := W) (ℓ := ℓ) z r
    let S := openSpectralDiskMultipleHitEvent (W := W) (ℓ := ℓ) z r
    ENNReal.ofReal (expectedOpenDiskMultipleHit W ℓ z r) ≤
      (∫⁻ p in U, (openSpectralAggregateRowMark p)⁻¹ ∂μ)^(1/2:ℝ)*
        (∫⁻ p in S, openSpectralAggregateRowMark p ∂μ)^(1/2:ℝ) := by
  intro μ U S
  rw [← openSpectralCountingLaw_multipleHitEvent]
  exact measure_le_marked_moments μ (fun _ h ↦ h.1) measurable_openSpectralAggregateRowMark
    (ae_restrict_of_ae (ae_openSpectralAggregateRowMark_ne_zero_ne_top hW))

end NHBandPoisson
