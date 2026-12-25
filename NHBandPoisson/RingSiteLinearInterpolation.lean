module

public import NHBandPoisson.RingIncrementPathCell
public import NHBandPoisson.CumulativeIncrements

/-! The linear interpolation of ring site values closes at the
periodic endpoint and converges in the uniform topology. -/

@[expose] public noncomputable section

open Filter
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def ringSiteLinearInterpolation (L : ℕ) (f : P) : P :=
  let x (i : Fin L) := f (quadraticRingSiteTime i)
  ContinuousMap.const unitInterval (f 0)+ringIncrementPathReadout L 1 ⟨logMassIncrements x,sum_logMassIncrements x⟩

theorem ringSiteLinearInterpolation_at_site {L : ℕ} (f : P) (i : Fin L) :
    ringSiteLinearInterpolation L f (quadraticRingSiteTime i)=f (quadraticRingSiteTime i) := by
  have h₀ : quadraticRingSiteTime (⟨0,i.pos⟩ : Fin L)=0 := by
    apply Subtype.ext
    simp [quadraticRingSiteTime]
  simp only [ringSiteLinearInterpolation,ContinuousMap.add_apply,ContinuousMap.const_apply,
    ringIncrementPathReadout_at_site,one_mul,sum_prefixBonds_logMassIncrements,h₀,add_sub_cancel]

theorem ringSiteLinearInterpolation_cell {L : ℕ} (hL : 0<L) (f : P) (t : unitInterval) :
    let j := quadraticRingLowerSite L hL t
    let θ := (L:ℝ)*(t:ℝ)-(j.val:ℝ)
    0≤θ ∧ θ≤1 ∧ ringSiteLinearInterpolation L f t =
      (1-θ)*f (quadraticRingSiteTime j)+θ*f (quadraticRingSiteTime (finRotate L j)) := by
  intro j θ
  obtain ⟨hlo,hhi⟩ := quadraticRingLowerSite_cell L hL t
  have h₀ : quadraticRingSiteTime (⟨0,hL⟩ : Fin L)=0 := by
    apply Subtype.ext
    simp [quadraticRingSiteTime]
  refine ⟨sub_nonneg.mpr hlo,by unfold θ; linarith only [hhi],?_⟩
  unfold ringSiteLinearInterpolation
  rw [ContinuousMap.add_apply,ContinuousMap.const_apply,
    ringIncrementPathReadout_cell 1 _ t j hlo hhi,one_mul,sum_prefixBonds_logMassIncrements,h₀]
  simp only [logMassIncrements]
  change f 0+((f (quadraticRingSiteTime j)-f 0)+θ*
    (f (quadraticRingSiteTime (finRotate L j))-f (quadraticRingSiteTime j)))=_
  ring

theorem norm_ringSiteLinearInterpolation_sub_le {L : ℕ} (hL : 0<L) (f g : P) :
    ‖ringSiteLinearInterpolation L f-ringSiteLinearInterpolation L g‖≤‖f-g‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  let j := quadraticRingLowerSite L hL t
  let θ := (L:ℝ)*(t:ℝ)-(j.val:ℝ)
  obtain ⟨hθ,hθ₁,hf⟩ := ringSiteLinearInterpolation_cell hL f t
  have hg := (ringSiteLinearInterpolation_cell hL g t).2.2
  let a := quadraticRingSiteTime j
  let b := quadraticRingSiteTime (finRotate L j)
  change ‖ringSiteLinearInterpolation L f t-ringSiteLinearInterpolation L g t‖≤_
  rw [hf,hg]
  change ‖((1-θ)*f a+θ*f b)-((1-θ)*g a+θ*g b)‖≤_
  rw [show (1-θ)*f a+θ*f b-((1-θ)*g a+θ*g b)=(1-θ)*(f-g) a+θ*(f-g) b by
    simp only [ContinuousMap.sub_apply]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hθ₁),Real.norm_of_nonneg hθ]
  calc
    _ ≤ (1-θ)*‖f-g‖+θ*‖f-g‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (sub_nonneg.mpr hθ₁))
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) hθ)
    _ = _ := by ring

theorem continuous_ringSiteLinearInterpolation {L : ℕ} (hL : 0<L) :
    Continuous (ringSiteLinearInterpolation L) :=
  (LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using norm_ringSiteLinearInterpolation_sub_le hL f g :
      LipschitzWith 1 (ringSiteLinearInterpolation L)).continuous

private def ringRightSiteTime {L : ℕ} (j : Fin L) : unitInterval :=
  ⟨((j.val:ℝ)+1)/(L:ℝ),by positivity,
    (div_le_one (Nat.cast_pos.mpr j.pos)).mpr (by exact_mod_cast j.isLt)⟩

private theorem ringRightSiteTime_apply {L : ℕ} (j : Fin L) (f : P) (hf : f 1=f 0) :
    f (quadraticRingSiteTime (finRotate L j))=f (ringRightSiteTime j) := by
  by_cases h : j.val+1<L
  · let : NeZero L := ⟨j.pos.ne'⟩
    have hj : finRotate L j=⟨j.val+1,h⟩ := by
      apply Fin.ext
      rw [finRotate_apply,Fin.add_def]
      change (j.val+1%L)%L=j.val+1
      rw [Nat.add_mod_mod,Nat.mod_eq_of_lt h]
    rw [hj]
    congr 1
    apply Subtype.ext
    simp only [quadraticRingSiteTime,ringRightSiteTime,Nat.cast_add,Nat.cast_one]
  · have he : j.val+1=L := by omega
    let : NeZero L := ⟨j.pos.ne'⟩
    have hj : finRotate L j=⟨0,j.pos⟩ := by
      apply Fin.ext
      rw [finRotate_apply,Fin.add_def]
      change (j.val+1%L)%L=0
      rw [Nat.add_mod_mod,he,Nat.mod_self]
    have hs : quadraticRingSiteTime (⟨0,j.pos⟩ : Fin L)=0 := by
      apply Subtype.ext
      simp [quadraticRingSiteTime]
    have ht : ringRightSiteTime j=1 := by
      apply Subtype.ext
      change ((j.val:ℝ)+1)/(L:ℝ)=1
      have he' : (j.val:ℝ)+1=(L:ℝ) := by exact_mod_cast he
      rw [he',div_self (Nat.cast_ne_zero.mpr j.pos.ne')]
    rw [hj,hs,ht,hf]

theorem tendsto_ringSiteLinearInterpolation (L : ℕ → ℕ) (hL : ∀ n, 0<L n)
    (hLen : Tendsto L atTop atTop) (f : P) (hf : f 1=f 0) :
    Tendsto (fun n ↦ ringSiteLinearInterpolation (L n) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,hfη⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous)) (ε/2) (half_pos hε)
  have hInv : Tendsto (fun n ↦ (L n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hLen)
  filter_upwards [hInv.eventually_lt_const hη] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
  intro t
  let j := quadraticRingLowerSite (L n) (hL n) t
  let θ := (L n:ℝ)*(t:ℝ)-(j.val:ℝ)
  obtain ⟨hθ,hθ₁,h⟩ := ringSiteLinearInterpolation_cell (hL n) f t
  let s := quadraticRingSiteTime j
  let u := ringRightSiteTime j
  have hs : dist s t<η := (dist_quadraticRingLowerSiteTime_le _ (hL n) t).trans_lt hn
  have hu : dist u t<η := by
    obtain ⟨hlo,hhi⟩ := quadraticRingLowerSite_cell (L n) (hL n) t
    have hD : 0<(L n:ℝ) := Nat.cast_pos.mpr (hL n)
    change |((j.val:ℝ)+1)/(L n:ℝ)-(t:ℝ)|<η
    have h₀ : (t:ℝ)≤((j.val:ℝ)+1)/(L n:ℝ) := (le_div_iff₀ hD).mpr (by rwa [mul_comm])
    rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    refine lt_of_le_of_lt ?_ hn
    rw [← one_div]
    calc
      _ = ((j.val:ℝ)+1-(L n:ℝ)*(t:ℝ))/(L n:ℝ) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by change (j.val:ℝ)≤(L n:ℝ)*(t:ℝ) at hlo; linarith) hD.le
  have ha := (hfη hs).le
  have hb := (hfη hu).le
  rw [dist_eq_norm] at ha hb
  change ‖ringSiteLinearInterpolation (L n) f t-f t‖≤_
  rw [h,ringRightSiteTime_apply j f hf]
  change ‖(1-θ)*f s+θ*f u-f t‖≤_
  rw [show (1-θ)*f s+θ*f u-f t=(1-θ)*(f s-f t)+θ*(f u-f t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hθ₁),Real.norm_of_nonneg hθ]
  calc
    _ ≤ (1-θ)*(ε/2)+θ*(ε/2) := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ₁)) (mul_le_mul_of_nonneg_left hb hθ)
    _ = _ := by ring

theorem tendsto_ringSiteLinearInterpolation_of_tendsto
    (L : ℕ → ℕ) (hL : ∀ n, 0<L n) (hLen : Tendsto L atTop atTop)
    {f : ℕ → P} {g : P} (hf : Tendsto f atTop (𝓝 g)) (hg : g 1=g 0) :
    Tendsto (fun n ↦ ringSiteLinearInterpolation (L n) (f n)) atTop (𝓝 g) := by
  have hD := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_ringSiteLinearInterpolation_sub_le (hL n) (f n) g)
      (by simpa only [sub_self,norm_zero] using (hf.sub (tendsto_const_nhds (x:=g))).norm))
  have h := (tendsto_ringSiteLinearInterpolation L hL hLen g hg).add hD
  rw [add_zero] at h
  exact h.congr fun n ↦ by abel

end NHBandPoisson
