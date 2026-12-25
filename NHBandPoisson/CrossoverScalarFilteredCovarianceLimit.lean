module

public import NHBandPoisson.CrossoverScalarFilteredCovariance

/-! The stationary scalar filter has explicit limiting
single-site variance and adjacent covariance. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem crossoverScalarFilterVariance_AR (q : ℝ) (l : ℕ) :
    let r := crossoverScalarARParameter q
    let b := (Real.sqrt (crossoverScalarARScale q))⁻¹*(1-r^(l+1))⁻¹
    crossoverScalarFilterVariance (l+1) (crossoverScalarARWeight q (l+1)) =
      b^2*∑ j ∈ Finset.range (l+1), (r^2)^j := by
  intro r b
  unfold crossoverScalarFilterVariance
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (crossoverScalarARWeight q (l+1) j)^2)]
  change (∑ j ∈ Finset.range (l+1), (b*r^j)^2)=_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow,pow_right_comm]

theorem crossoverScalarFilterAdjacentCovariance_AR (q : ℝ) (l : ℕ) :
    let r := crossoverScalarARParameter q
    let b := (Real.sqrt (crossoverScalarARScale q))⁻¹*(1-r^(l+1))⁻¹
    crossoverScalarFilterAdjacentCovariance (l+1) (crossoverScalarARWeight q (l+1)) =
      b^2*(r*(∑ j ∈ Finset.range l, (r^2)^j)+r^l) := by
  intro r b
  unfold crossoverScalarFilterAdjacentCovariance
  change (∑ j : Fin (l+1), (b*r^j.val)*(b*r^(finRotate (l+1) j).val))=_
  rw [Fin.sum_univ_castSucc]
  have h1 (j : Fin l) : (finRotate (l+1) j.castSucc).val=j.val+1 := coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)
  have h2 : (finRotate (l+1) (Fin.last l)).val=0 := by simp [coe_finRotate]
  simp only [h1,h2,Fin.val_castSucc,Fin.val_last,pow_zero,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (b*r^j)*(b*r^(j+1)))]
  have h (j : ℕ) : (b*r^j)*(b*r^(j+1))=b^2*(r*(r^2)^j) := by
    rw [pow_succ r j,pow_right_comm r 2 j]
    rw [pow_two (r^j)]
    ring
  simp only [h,← Finset.mul_sum]
  ring

private theorem crossoverScalarFilterCenteredCorrection {n : ℕ} (hn : 0<n) (w : ℕ → ℝ)
    (e : Equiv.Perm (Fin n)) :
    let S := ∑ j : Fin n, w j.val
    (∑ j : Fin n, crossoverPinnedScalarFilter n w j.val*crossoverPinnedScalarFilter n w (e j).val) =
      (∑ j : Fin n, w j.val*w (e j).val)-S^2/n := by
  intro S
  let m := S/(n:ℝ)
  have hm : ∑ j ∈ Finset.range n, w j = S := (Fin.sum_univ_eq_sum_range w n).symm
  have hN : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [crossoverPinnedScalarFilter,hm]
  change (∑ j : Fin n, (w j.val-m)*(w (e j).val-m))=_
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Equiv.sum_comp e (fun j : Fin n ↦ w j.val)]
  change _ - m*S-(S*m-(n:ℝ)*m*m) = _
  unfold m
  field_simp
  ring

theorem crossoverScalarFilterVariance_pinned {n : ℕ} (hn : 0<n) (w : ℕ → ℝ) :
    crossoverScalarFilterVariance n (crossoverPinnedScalarFilter n w) =
      crossoverScalarFilterVariance n w-(∑ j ∈ Finset.range n, w j)^2/n := by
  simpa only [Equiv.refl_apply,← pow_two,crossoverScalarFilterVariance,Fin.sum_univ_eq_sum_range] using
    crossoverScalarFilterCenteredCorrection hn w (Equiv.refl _)

theorem crossoverScalarFilterAdjacentCovariance_pinned {n : ℕ} (hn : 0<n) (w : ℕ → ℝ) :
    crossoverScalarFilterAdjacentCovariance n (crossoverPinnedScalarFilter n w) =
      crossoverScalarFilterAdjacentCovariance n w-(∑ j ∈ Finset.range n, w j)^2/n := by
  simpa only [crossoverScalarFilterAdjacentCovariance,Fin.sum_univ_eq_sum_range] using
    crossoverScalarFilterCenteredCorrection hn w (finRotate n)

def crossoverScalarInfiniteVariance (q : ℝ) : ℝ :=
  (crossoverScalarARScale q * (1-(crossoverScalarARParameter q)^2))⁻¹

theorem tendsto_crossoverScalarAR_pinned_covariance
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    Tendsto (fun n ↦ crossoverScalarFilterVariance (L n) (w n)) atTop (𝓝 (crossoverScalarInfiniteVariance q₀)) ∧
      Tendsto (fun n ↦ crossoverScalarFilterAdjacentCovariance (L n) (w n)) atTop
        (𝓝 (crossoverScalarARParameter q₀*crossoverScalarInfiniteVariance q₀)) := by
  intro L w
  let r (n : ℕ) := crossoverScalarARParameter (q n)
  let r₀ := crossoverScalarARParameter q₀
  let κ (n : ℕ) := crossoverScalarARScale (q n)
  let κ₀ := crossoverScalarARScale q₀
  let B (n : ℕ) := (Real.sqrt (κ n))⁻¹*(1-(r n)^(L n))⁻¹
  let B₀ := (Real.sqrt κ₀)⁻¹
  have hCoeffs := crossoverScalarAR_coefficients h₀ hδ hδ₁ h₀'
  have hκ₀ : 0<κ₀ := (by norm_num : (0:ℝ)<1/9).trans_le hCoeffs.1
  have hr₀ : |r₀|<1 := hCoeffs.2.1.trans_lt (sub_lt_self _ (half_pos hδ))
  have hR₀ : 0<1-r₀^2 := by
    rw [← sq_abs]
    exact sub_pos.mpr (by simpa only [one_pow] using pow_lt_pow_left₀ hr₀ (abs_nonneg r₀) (by decide : (2:ℕ)≠0))
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hr : Tendsto r atTop (𝓝 r₀) :=
    (continuousAt_crossoverScalarARParameter h₀ hδ hδ₁ h₀').tendsto.comp hq
  have hκ : Tendsto κ atTop (𝓝 κ₀) := continuous_crossoverScalarARScale.continuousAt.tendsto.comp hq
  have hPow (t : ℕ → ℕ) (ht : Tendsto t atTop atTop) :
      Tendsto (fun n ↦ (r n)^(t n)) atTop (𝓝 0) := by
    let b := 1-δ/2
    have hb : 0≤b := by unfold b; linarith only [hδ₁]
    have hb' : b<1 := by unfold b; linarith only [hδ]
    have hU := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').comp ht
    have hD := hU.neg
    rw [neg_zero] at hD
    have he : ∀ᶠ n in atTop, |r n ^ t n| ≤ b ^ t n := by
      filter_upwards [hBulk] with n hn
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (crossoverScalarAR_coefficients hn.1 hδ hδ₁ hn.2).2.1 _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hD hU
      (he.mono fun _ hn ↦ (abs_le.mp hn).1) (he.mono fun _ hn ↦ (abs_le.mp hn).2)
  have hP := hPow l hl
  have hPL := hPow L hL
  have hB : Tendsto B atTop (𝓝 B₀) := by
    have hF := (hκ.sqrt.inv₀ (Real.sqrt_pos.mpr hκ₀).ne').mul
      ((hPL.const_sub 1).inv₀ (by norm_num : (1:ℝ)-0≠0))
    simpa only [B,B₀,sub_zero,inv_one,mul_one] using hF
  have hGeom (t : ℕ → ℕ) (ht : Tendsto t atTop atTop) :
      Tendsto (fun n ↦ (1-((r n)^2)^(t n))/(1-(r n)^2)) atTop (𝓝 (1/(1-r₀^2))) := by
    have h := (((hPow t ht).pow 2).const_sub 1).div ((hr.pow 2).const_sub 1) hR₀.ne'
    change Tendsto (fun n ↦ (1-((r n)^(t n))^2)/(1-(r n)^2)) atTop _ at h
    simpa only [← pow_mul,Nat.mul_comm (2:ℕ),zero_pow (by decide : (2:ℕ)≠0),sub_zero] using h
  have hT : ∀ᶠ n in atTop, 0 < 1-(r n)^2 := by
    filter_upwards [hBulk] with n hn
    have hs := (crossoverScalarAR_coefficients hn.1 hδ hδ₁ hn.2).2.1.trans_lt (sub_lt_self _ (half_pos hδ))
    rw [← sq_abs]
    exact sub_pos.mpr (by simpa only [one_pow] using pow_lt_pow_left₀ hs (abs_nonneg _) (by decide : (2:ℕ)≠0))
  have hCorrection : Tendsto (fun n ↦ (∑ j ∈ Finset.range (L n), crossoverScalarARWeight (q n) (L n) j)^2/
      (L n:ℝ)) atTop (𝓝 0) := by
    have hW : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
    have hUp := (tendsto_inv_atTop_zero.comp hW).const_mul ((12/δ^2)^2)
    rw [mul_zero] at hUp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp ?_ ?_
    · exact Eventually.of_forall fun _ ↦ by positivity
    · filter_upwards [hBulk] with n hn
      have hSum := sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2 (Nat.succ_pos (l n)) (Nat.zero_le (L n))
      simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at hSum
      have hA := (Finset.abs_sum_le_sum_abs _ _).trans hSum
      rw [div_eq_mul_inv,← sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA _) (by positivity)
  have hV := (((hB.pow 2).mul (hGeom L hL)).sub hCorrection)
  have hC := (((hB.pow 2).mul ((hr.mul (hGeom l hl)).add hP)).sub hCorrection)
  have hConst : B₀^2*(1/(1-r₀^2))=crossoverScalarInfiniteVariance q₀ := by
    unfold B₀ κ₀ r₀ crossoverScalarInfiniteVariance
    rw [inv_pow,Real.sq_sqrt hκ₀.le,one_div,← mul_inv]
  rw [sub_zero,hConst] at hV
  have hc₀ : B₀^2*(r₀*(1/(1-r₀^2))+0)-0=r₀*crossoverScalarInfiniteVariance q₀ := by
    rw [add_zero,sub_zero,← hConst]
    ring
  rw [hc₀] at hC
  refine ⟨hV.congr' ?_,hC.congr' ?_⟩
  · filter_upwards [hT] with n hn
    have he (m : ℕ) : (∑ j ∈ Finset.range m, ((r n)^2)^j) =
        (1-((r n)^2)^m)/(1-(r n)^2) := (eq_div_iff hn.ne').mpr (geom_sum_mul_neg _ _)
    rw [crossoverScalarFilterVariance_pinned (Nat.succ_pos _),
      crossoverScalarFilterVariance_AR (q n) (l n),he]
  · filter_upwards [hT] with n hn
    have he (m : ℕ) : (∑ j ∈ Finset.range m, ((r n)^2)^j) =
        (1-((r n)^2)^m)/(1-(r n)^2) := (eq_div_iff hn.ne').mpr (geom_sum_mul_neg _ _)
    rw [crossoverScalarFilterAdjacentCovariance_pinned (Nat.succ_pos _),
      crossoverScalarFilterAdjacentCovariance_AR (q n) (l n),he]

end NHBandPoisson
