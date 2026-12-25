module

public import NHBandPoisson.PoissonNearPartition
public import NHBandPoisson.OpenShortPathSecondMoment

/-! Section 7.3, Step 2. Sum the uniform little-o estimate (6.2)(i)
over the paths. The old path bound suffices for the squared first moments.
Its logarithmic multiple-hit error is not used. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

/-- The short-path clause of Lemma 6.2, in uniform epsilon form. -/
def OpenNearMultipleHit (δ : ℝ) : Prop :=
  ∀ ε>0,∃ η>0,∃ W₀ : ℕ,∀ W l : ℕ,W₀≤W → W≤l → l≤W^2 →
    ∀ z : ℂ,∀ r>0,ball z r⊆bulk (δ/2) → r*Real.sqrt ((W*l:ℕ):ℝ)≤η →
      expectedOpenDiskMultipleHit W l z r ≤ ε*((W*l:ℕ):ℝ)*(Real.pi*r^2)

def IsPoissonNearPartition (W L : ℕ) (P : OpenPathPartition L) : Prop :=
  let k := poissonNearBlocks W L
  W≤k ∧ P.minimumLength k ∧ ∀ i : P.Leaf,P.leafLength i<2*k ∧ P.leafLength i≤W^2

theorem exists_isPoissonNearPartition {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)) :
    ∃ P : ∀ n,OpenPathPartition (L n), ∀ᶠ n in atTop, IsPoissonNearPartition (W n) (L n) (P n) := by
  obtain ⟨P,hP⟩ := exists_poissonNearPartition hW hb hNear
  exact ⟨P,hP.mono fun n hn ↦ ⟨hn.1,hn.2.2.1,fun i ↦
    ⟨(hn.2.2.2 i).2.1,(hn.2.2.2 i).2.2.1⟩⟩⟩

theorem poissonNear_disk_scale {c R s : ℝ} (hc : 0<c) (hR : 0<R) (hs : 0<s)
    {W L l : ℕ} (hW : 1≤W) (hL : 1≤L) (hb : 2≤poissonAspectRoot W L)
    (hl : l≤2*poissonNearBlocks W L) (hSN : c*((W*L:ℕ):ℝ)≤s^2) :
    R/s*Real.sqrt ((W*l:ℕ):ℝ)≤R/Real.sqrt c*Real.sqrt (2/poissonAspectRoot W L) := by
  have hN : (0:ℝ)<((W*L:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hW hL
  have hs' : Real.sqrt (c*((W*L:ℕ):ℝ))≤s := (Real.sqrt_le_left hs.le).mpr hSN
  calc
    _ ≤ R/Real.sqrt (c*((W*L:ℕ):ℝ))*Real.sqrt ((W*l:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hR.le (by positivity) hs') (Real.sqrt_nonneg _)
    _ = R/Real.sqrt c*Real.sqrt (((W*l:ℕ):ℝ)/((W*L:ℕ):ℝ)) := by
      rw [Real.sqrt_mul hc.le,Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (poissonNear_site_fraction hW hb hl))
      (by positivity)

set_option maxHeartbeats 1600000 in
theorem poissonNear_pathDiskMoments_tendsto
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hHits : OpenNearMultipleHit δ)
    {W L : ℕ→ℕ} {z : ℕ→ℂ} {s : ℕ→ℝ} (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n,z n∈bulk δ) (hS : ∀ n,0<s n) (hS_top : Tendsto s atTop atTop)
    (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤s n^2)
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n) (hGrow : Tendsto W atTop atTop)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop,IsPoissonNearPartition (W n) (L n) (P n))
    {R : ℝ} (hR : 0<R) :
    Tendsto (fun n ↦ ∑ i : (P n).Leaf,
      expectedOpenUnfoldedDiskCount (W n) ((P n).leafLength i) (s n) (z n) R ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∑ i : (P n).Leaf,
      expectedOpenDiskMultipleHit (W n) ((P n).leafLength i) (z n) (R/s n)) atTop (𝓝 0) := by
  let b n := poissonAspectRoot (W n) (L n)
  let area := Real.pi*R^2/c
  have ha : 0<area := by unfold area; positivity
  have hq : Tendsto (fun n ↦ 2/b n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def,b] using (tendsto_inv_atTop_zero.comp hb).const_mul 2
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
    filter_upwards [hP,hBall,hGrow.eventually_ge_atTop M,hb.eventually_ge_atTop 2] with n hp hB hm hn
    have h := (poisson_pathDiskMoments_le hc hC hD hOpen hOld (hW n) (hL n) (P n)
      (hm.trans hp.1) ((hW n).trans hp.1) hp.2.1 (fun i ↦ (hp.2.2 i).1.le)
      (hS n) (hSN n) hR hB).1
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Nat.cast_mul]
    exact poissonNear_site_fraction (hW n) hn (by omega)
  · have hsmall : Tendsto (fun n ↦ R/Real.sqrt c*Real.sqrt (2/b n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,mul_zero] using hq.sqrt.const_mul (R/Real.sqrt c)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε/2/area
    have hd : 0<d := by unfold d; positivity
    obtain ⟨η,hη,W₀,hHit⟩ := hHits d hd
    filter_upwards [hP,hBall,hGrow.eventually_ge_atTop W₀,hb.eventually_ge_atTop 2,
      hsmall.eventually_le_const hη] with n hp hB hw hn ht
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
        have hi := hp.1.trans ((P n).leafLength_ge_of_minimumLength hp.2.1 i)
        exact hHit _ _ hw hi (hp.2.2 i).2 _ _ (div_pos hR (hS n)) hB
          ((poissonNear_disk_scale hc hR (hS n) (hW n) (hL n) hn (hp.2.2 i).1.le (hSN n)).trans ht)
      _ = d*((W n*L n:ℕ):ℝ)*(Real.pi*(R/s n)^2) := by rw [← Finset.sum_mul,← Finset.mul_sum,hSum]
      _ ≤ d*((W n*L n:ℕ):ℝ)*(area/((W n*L n:ℕ):ℝ)) := by gcongr
      _ = ε/2 := by unfold d; field_simp
      _ < ε := half_lt_self hε

end NHBandPoisson
