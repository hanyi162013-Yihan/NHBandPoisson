module

public import NHBandPoisson.PoissonPrefactorMixture

/-! Summing the marginal score along the moving segment. A layer of width W costs
only a bounded error after multiplication by the displacement. Only the two
incident edges can carry a derivative of size W. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem probe_shallow_card (n m : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ pathBondDepth i < m).card ≤ 2*m := by
  let S := Finset.univ.filter fun i : Fin n ↦ pathBondDepth i < m
  let f (i : S) : Fin (2*m) :=
    ⟨if i.val.val < m then i.val.val else m+(n-1-i.val.val), by
      have h : pathBondDepth i.val < m := (Finset.mem_filter.mp i.property).2
      unfold pathBondDepth at h
      split <;> omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' := congrArg Fin.val h
    simp only [f] at h'
    apply Subtype.ext
    apply Fin.ext
    have hi := i.val.isLt
    have hj := j.val.isLt
    split_ifs at h' <;> omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem probe_shallow_sum (n m : ℕ) {a : ℝ} (ha : 0≤a) :
    (∑ i : Fin n, if pathBondDepth i < m then a else 0) ≤ 2*(m:ℝ)*a := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast probe_shallow_card n m) ha

theorem probe_massSlope_segment (r j : Fin (n+1)) {d : ℕ} (hd : d = openBlockDistance r j)
    (i : Fin d) :
    growingDensityPinnedMassSlope (growingDensityPathOffset r.val (probeSegment r j hd i)) =
      probeSegmentSign r j/2 := by
  unfold openBlockDistance at hd
  simp only [growingDensityPinnedMassSlope,growingDensityPathOffset,probeSegment,probeSegmentSign]
  have hi := i.isLt
  push_cast
  split_ifs <;> first | rfl | (norm_num; omega)

theorem probe_marginal_score_sum (k : ℕ) (r j : Fin (n+2)) {q δ D : ℝ} (hδ : 0<δ)
    (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (hD : 0≤D)
    (y : Fin (n+1) → ℝ) (hy : ∀ i, |y i| ≤ D)
    (hs : ∀ i, k+2 ≤ growingDensityPinBondDepth r i → ∀ b,
      |growingDensityPinnedBranchLogScore (k+2) r b q y i| ≤ 1/32) :
    |(∑ i, probeRatioDirection r j i * growingDensityPinnedMarginalScore k r q i y) -
      (openBlockDistance r j:ℝ)/2| ≤ (openBlockDistance r j:ℝ)/32 + 80*((k:ℝ)+2) := by
  let d := openBlockDistance r j
  let e : Fin d → Fin (n+1) := probeSegment r j rfl
  let σ := probeSegmentSign r j
  let S (i : Fin d) := growingDensityPinnedMarginalScore k r q (e i) y
  let w := (k:ℝ)+2
  have hw' : 2≤w := by unfold w; simp
  have hσ : |σ|=1 := by unfold σ probeSegmentSign; split <;> simp
  have hσ' : σ*σ=1 := by unfold σ probeSegmentSign; split <;> simp
  have hpoint (i : Fin d) :
      |S i - σ/2| ≤ 1/32 + (if pathBondDepth i < k+2 then 14 else 0) +
        (if pathBondDepth i < 1 then 20*w else 0) := by
    by_cases h0 : pathBondDepth i < 1
    · rw [ite_eq_left h0,ite_eq_left (show pathBondDepth i < k+2 by omega)]
      have h1 : |S i| ≤ 20+3*q*w :=
        abs_growingDensityPartialDeriv_log_pinnedMarginalPrefactor_le k r hδ hq hw y (e i)
      apply (abs_sub _ _).trans
      rw [abs_div,hσ]
      norm_num
      nlinarith only [h1,hw',hq.2,hδ,mul_nonneg (show 0≤1-q by linarith [hq.2])
        (show 0≤w by linarith)]
    have hdep : 1 ≤ growingDensityPinBondDepth r (e i) :=
      (le_of_not_gt h0).trans (probeSegment_depth r j rfl i)
    have hl : (e i).succ ≠ r := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      unfold growingDensityPinBondDepth at hdep
      omega
    have hr : (e i).castSucc ≠ r := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc] at hv
      unfold growingDensityPinBondDepth at hdep
      omega
    rw [ite_eq_right h0,add_zero]
    change |S i - probeSegmentSign r j/2| ≤ _
    rw [← probe_massSlope_segment r j rfl i]
    by_cases h : pathBondDepth i < k+2
    · rw [ite_eq_left h]
      have h14 (b : Bool) := abs_growingDensityPinnedBranchLogScore_le (k+2) r b q hq.1 y (e i)
        (growingDensityPinnedTableBranchSum_pos (by omega) r b q δ D hq.1 hδ hq.2
          (by exact_mod_cast hw) hD y hy)
      exact (probe_marginal_score_off k r hδ hq hw _ hl hr y h14).trans (by norm_num)
    · rw [ite_eq_right h,add_zero]
      exact probe_marginal_score_off k r hδ hq hw _ hl hr y
        (hs _ ((le_of_not_gt h).trans (probeSegment_depth r j rfl i)))
  rw [probeSegment_sum r j rfl]
  have he : σ*(∑ i,S i) - (d:ℝ)/2 = σ * ∑ i, (S i - σ/2) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linear_combination (d:ℝ)/2 * hσ'
  change |σ*(∑ i,S i) - (d:ℝ)/2| ≤ _
  rw [he,abs_mul,hσ,one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hpoint i).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have h1 := probe_shallow_sum d (k+2) (by norm_num : (0:ℝ)≤14)
  have h2 := probe_shallow_sum d 1 (by linarith : 0≤20*w)
  push_cast at h1 h2
  change _ ≤ (d:ℝ)/32 + 80*w
  unfold w at *
  linarith only [h1,h2,hw']

end NHBandPoisson

