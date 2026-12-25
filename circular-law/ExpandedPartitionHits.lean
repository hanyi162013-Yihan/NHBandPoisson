module

public import PoissonSectionSix
public import NHBandPoisson.ExpandedPartitionGeometry
public import NHBandPoisson.PoissonNearPathErrors

/-! Section 7.3, Step 2. The same partition may simultaneously contain
pieces in the two different cases of Lemma 6.2. Both errors are bounded
uniformly in the test center and in the choice of pieces. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

private theorem expanded_leaf_scales {c R s : ℝ} (hc : 0 < c) (hR : 0 < R) (hs : 0 < s)
    {W L : ℕ} (hw : 1 ≤ W) (hl : 1 ≤ L) {P : OpenPathPartition L}
    (hp : ExpandedBalancedPartition W L P) (hSN : c*((W*L:ℕ):ℝ) ≤ s^2)
    {M : ℕ} (hk : M*W ≤ expandedPartitionBlocks W L)
    (h₁ : R/Real.sqrt c*Real.sqrt (2/expandedPartitionScale W L) ≤ 1/(M:ℝ))
    (h₂ : R/Real.sqrt c*(8/expandedPartitionScale W L) ≤ 1/(M:ℝ)) (i : P.Leaf) :
    let n := P.leafLength i
    let m := ((W*n:ℕ):ℝ)
    (M ≤ W ∧ W ≤ n ∧ n ≤ W^2 ∧ R/s*Real.sqrt m ≤ 1/(M:ℝ)) ∨
    (M ≤ n ∧ R/s*m ≤ 1/(M:ℝ)) := by
  intro n m
  have hN : (0:ℝ) < ((W*L:ℕ):ℝ) := by positivity
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hb : Real.sqrt (c*((W*L:ℕ):ℝ)) ≤ s := (Real.sqrt_le_left hs.le).mpr hSN
  have ht := div_le_div_of_nonneg_left hR.le (by positivity) hb
  rw [Real.sqrt_mul hc.le] at ht
  have hn : expandedPartitionBlocks W L ≤ n := P.leafLength_ge_of_minimumLength hp.min i
  rcases le_or_gt n (W^2) with h|h
  · left
    have hx : M ≤ W :=
      le_of_mul_le_mul_right ((hk.trans hn).trans (h.trans_eq (sq W))) (show 0 < W from hw)
    refine ⟨hx,hp.spans.trans hn,h,?_⟩
    calc
      _ ≤ R/(Real.sqrt c*Real.sqrt ((W*L:ℕ):ℝ))*Real.sqrt m := by gcongr
      _ = R/Real.sqrt c*Real.sqrt (m/((W*L:ℕ):ℝ)) := by
        rw [Real.sqrt_div hm]
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hp.sites i))
        (by positivity : 0 ≤ R/Real.sqrt c)).trans h₁
  · right
    refine ⟨(Nat.le_mul_of_pos_right _ hw).trans (hk.trans hn),?_⟩
    calc
      _ ≤ R/(Real.sqrt c*Real.sqrt ((W*L:ℕ):ℝ))*m := by gcongr
      _ = R/Real.sqrt c * (m / Real.sqrt ((W*L:ℕ):ℝ)) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp.long i h)
        (by positivity : 0 ≤ R/Real.sqrt c)).trans h₂

set_option maxHeartbeats 1600000 in
theorem expanded_partition_disk_moments
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    {W L : ℕ→ℕ} {z : ℕ→ℂ} {s : ℕ→ℝ} (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n,z n∈bulk δ) (hS : ∀ n,0<s n) (hS_top : Tendsto s atTop atTop)
    (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤ s n^2)
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop,ExpandedBalancedPartition (W n) (L n) (P n))
    {R : ℝ} (hR : 0<R) :
    Tendsto (fun n ↦ ∑ i : (P n).Leaf,
      expectedOpenUnfoldedDiskCount (W n) ((P n).leafLength i) (s n) (z n) R ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∑ i : (P n).Leaf,
      expectedOpenDiskMultipleHit (W n) ((P n).leafLength i) (z n) (R/s n)) atTop (𝓝 0) := by
  have hRatio := tendsto_expandedPartitionBlocks_div hW hb
  have hlen (M : ℕ) : ∀ᶠ n in atTop, M*W n ≤ expandedPartitionBlocks (W n) (L n) := by
    filter_upwards [hRatio.eventually_ge_atTop (M:ℝ)] with n hn
    have hw := hW n
    exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ) < W n)).mp hn
  have hscale := tendsto_expandedPartitionScale hW hb
  let b n := expandedPartitionScale (W n) (L n)
  let area := Real.pi*R^2/c
  have ha : 0<area := by unfold area; positivity
  have hq : Tendsto (fun n ↦ 2/b n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def,b] using (tendsto_inv_atTop_zero.comp hscale).const_mul 2
  have hBall : ∀ᶠ n in atTop,ball (z n) (R/s n)⊆bulk (δ/2) := by
    filter_upwards [hS_top.eventually_ge_atTop (8*R/δ)] with n hsBig
    have hGeo : (‖(0:ℂ)‖+R)/s n≤δ/8 := by
      simp only [norm_zero,zero_add]
      apply (div_le_iff₀ (hS n)).mpr
      linarith [(div_le_iff₀ hδ).mp hsBig]
    have hh := unfolded_closedBall_subset_bulk hδ hδ'.le (hS n) (hZ n) hGeo
    simpa only [zero_div,add_zero] using ball_subset_closedBall.trans hh
  constructor
  · obtain ⟨C,hC,_,_,D,hD,M,_,hOpen,hOld⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
    have hu := hq.const_mul (2*(C*area)^2)
    rw [mul_zero] at hu
    refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) ?_ hu
    filter_upwards [hP,hBall,hlen M,hscale.eventually_ge_atTop 2] with n hp hB hm hn
    have h := (poisson_pathDiskMoments_le hc hC hD hOpen hOld (hW n) (hL n) (P n)
      ((Nat.le_mul_of_pos_right _ (hW n)).trans hm) ((hW n).trans hp.spans) hp.min (fun i ↦ (hp.max i).le)
      (hS n) (hSN n) hR hB).1
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Nat.cast_mul]
    exact expandedPartition_site_fraction (hW n) hn (by omega)
  · have hsmall : Tendsto (fun n ↦ R/Real.sqrt c*Real.sqrt (2/b n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,mul_zero] using hq.sqrt.const_mul (R/Real.sqrt c)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε/2/area
    have hd : 0<d := by unfold d; positivity
    have hlong : Tendsto (fun n ↦ R/Real.sqrt c*(8/b n)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def,b] using
        ((tendsto_inv_atTop_zero.comp hscale).const_mul 8).const_mul (R/Real.sqrt c)
    obtain ⟨M,hM,hHit⟩ := poisson_lemma6_2_uniform hδ hδ' hd
    have hM' : (0:ℝ) < 1/M := by positivity
    filter_upwards [hP,hBall,hlen M,hsmall.eventually_le_const hM',
      hlong.eventually_le_const hM'] with n hp hB hm ht hu
    have hN : (0:ℝ)<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW n) (hL n)
    have hArea : Real.pi*(R/s n)^2≤area/((W n*L n:ℕ):ℝ) := by
      unfold area
      rw [div_pow,div_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc hN) (hSN n)
    have hSum : (∑ i : (P n).Leaf,((W n*(P n).leafLength i:ℕ):ℝ))=((W n*L n:ℕ):ℝ) := by
      push_cast
      rw [← Finset.mul_sum,← Nat.cast_sum,(P n).sum_leafLength]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ expectedOpenDiskMultipleHit_nonneg _ _ _ _)]
    calc
      _ ≤ ∑ i : (P n).Leaf,d*((W n*(P n).leafLength i:ℕ):ℝ)*(Real.pi*(R/s n)^2) := by
        apply Finset.sum_le_sum
        intro i _
        exact (hHit _ _ (hW n) _ _ (div_pos hR (hS n)) hB
          (expanded_leaf_scales hc hR (hS n) (hW n) (hL n) hp (hSN n) hm ht hu i)).2
      _ = d*((W n*L n:ℕ):ℝ)*(Real.pi*(R/s n)^2) := by rw [← Finset.sum_mul,← Finset.mul_sum,hSum]
      _ ≤ d*((W n*L n:ℕ):ℝ)*(area/((W n*L n:ℕ):ℝ)) := by gcongr
      _ = ε/2 := by unfold d; field_simp
      _ < ε := half_lt_self hε

end NHBandPoisson

