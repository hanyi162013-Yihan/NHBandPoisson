module

public import NHBandPoisson.PoissonMarkThreshold

/-! Section 7.3, Step 5. Convert the derivative tail in Lemma 7.1
into the required small loss for the coupled paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem poisson_mark_cost_sum {W L : ℕ} (P : OpenPathPartition L) (z : ℂ) (r : ℝ)
    {E : ℝ} (hE : 0≤E) :
    (∑ j,ENNReal.ofReal (E*((W*P.leafLength j:ℕ):ℝ))*volume (ball z r))=
      ENNReal.ofReal (E*((W*L:ℕ):ℝ))*volume (ball z r) := by
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg hE (Nat.cast_nonneg _)),
    ← Finset.mul_sum,← Nat.cast_sum,← Finset.mul_sum,P.sum_leafLength]

set_option maxHeartbeats 2400000 in
theorem poissonNearBadMarks_of_derivative_tail
    (hLowerAll : ∀ δ : ℝ,0<δ → δ<1 → ∃ a>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,a≤bulkMeanDensityLimit W z)
    (hTail : PoissonOpenDerivativeTail) : PoissonNearBadMarks := by
  intro δ W L z P hCut R hR ε hε
  have hδ := hCut.delta_pos
  have hδ' := hCut.delta_lt
  have hW := hCut.width
  have hL := hCut.length
  have hz := hCut.center
  have hb := hCut.aspect
  have hNear := hCut.near
  have hP := hCut.sizes
  have hGrow := tendsto_width_of_poissonAspectRoot_near hb hNear
  let t := poissonCutScale W L z
  obtain ⟨a,ha,hLower⟩ := hLowerAll δ hδ hδ'
  let ν n := bulkMeanDensityLimit (W n) (z n)
  have hν (n : ℕ) : a≤ν n := hLower _ (hW n) _ (hz n)
  have hL₁ (n : ℕ) : 1≤L n := (by decide : 1≤4).trans (hL n)
  have hN : Tendsto (fun n ↦ W n*L n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right _ (hL₁ n)) hGrow
  have hN₀ (n : ℕ) : (0:ℝ)<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW n) (hL₁ n)
  have ht n : 0<t n := Real.sqrt_pos_of_pos (mul_pos (hN₀ n) (ha.trans_le (hν n)))
  have he n : t n^2=((W n*L n:ℕ):ℝ)*ν n := Real.sq_sqrt
    (mul_nonneg (hN₀ n).le (ha.le.trans (hν n)))
  have hlo n : Real.sqrt a*Real.sqrt ((W n*L n:ℕ):ℝ)≤t n := by
    rw [← Real.sqrt_mul ha.le,mul_comm a]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hν n) (hN₀ n).le)
  have htop : Tendsto t atTop atTop := tendsto_atTop_mono hlo
    ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul_atTop
      (Real.sqrt_pos_of_pos ha))
  have hSN (n : ℕ) : a*((W n*L n:ℕ):ℝ)≤t n^2 := by
    rw [he,mul_comm a]
    exact mul_le_mul_of_nonneg_left (hν n) (hN₀ n).le
  have hδ₂ : 0<δ/2 := by positivity
  have hδ₂' : δ/2<1 := by linarith
  obtain ⟨C,hC,_,_,M,hM,hInv,_⟩ := exists_secondInverseMarkBounds hδ₂ hδ₂'
  let V := Real.pi*R^2/a
  have hV : 0<V := by unfold V; positivity
  let E := ε/V
  have hE : 0<E := div_pos hε hV
  obtain ⟨A,hA,κ,hκ,η,hη,hCoeff⟩ := exists_poisson_mark_thresholds hE hC
  obtain ⟨b,hb₀,W₀,hTail'⟩ := hTail (δ/2) hδ₂ hδ₂' η hη
  refine ⟨min A b,lt_min hA hb₀,?_⟩
  filter_upwards [hP,hb.eventually_ge_atTop 2,hGrow.eventually_ge_atTop M,
    hGrow.eventually_ge_atTop W₀,(tendsto_poissonNear_rim_bound hb).eventually (gt_mem_nhds hκ),
    htop.eventually_ge_atTop (8*R/δ)] with n hp hB hm hw₀ hrim hBig
  have hball : ball (z n) (R/t n)⊆bulk (δ/2) := by
    have hGeo : (‖(0:ℂ)‖+R)/t n≤δ/8 := by
      simp only [norm_zero,zero_add]
      apply (div_le_iff₀ (ht n)).mpr
      linarith [(div_le_iff₀ hδ).mp hBig]
    have hh := unfolded_closedBall_subset_bulk hδ hδ'.le (ht n) (hz n) hGeo
    simpa only [zero_div,add_zero] using ball_subset_closedBall.trans hh
  let core := poissonCutCore W P n
  have hOne (j : (P n).Leaf) :
      (∫⁻ Q,poissonMarkDiskCost (core j) A b (z n) (R/t n) Q ∂openMatrixLaw (W n) ((P n).leafLength j))≤
      ENNReal.ofReal (E*((W n*(P n).leafLength j:ℕ):ℝ))*volume (ball (z n) (R/t n)) := by
    have hlen := (P n).leafLength_ge_of_minimumLength hp.2.1 j
    have hl := hp.1.trans hlen
    have hl₁ := (hW n).trans hl
    have hTailj := hTail' _ _ hw₀ (hW n) hl (hp.2.2 j).2 (z n) _
      (div_pos hR (ht n)) hball
    have hRim := poissonPathRim_card_fraction (hW n) hl₁ hB hlen hrim.le
    refine (lintegral_poissonMarkDiskCost_le (core j) hA hC hκ.le hη.le hInv
      (hW n) hl₁ (hm.trans hl) hball hRim hTailj).trans ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg _))) bot_le
  refine (lintegral_poissonCut_bad_le (b:=b) (P n) core (hW n) hA (ht n) (z n) R).trans
    ((Finset.sum_le_sum fun j _ ↦ hOne j).trans ?_)
  rw [poisson_mark_cost_sum (P n) _ _ hE.le]
  refine (poisson_mark_area_le hE.le (ht n) hR ha (hSN n) (z n)).trans_eq ?_
  change ENNReal.ofReal (ε/V*V)=_
  rw [div_mul_cancel₀ _ hV.ne']

end NHBandPoisson
