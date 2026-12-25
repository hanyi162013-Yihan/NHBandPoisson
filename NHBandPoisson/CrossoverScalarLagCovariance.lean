module

public import NHBandPoisson.CrossoverScalarQuadraticLimit

/-! Cyclic scalar reference correlations at arbitrary fixed lags. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

def crossoverScalarFilterLagCovariance (n : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, w j*w ((j+k)%n)

theorem integral_crossoverFilteredScalar_lag {L : ℕ} [NeZero L] (w : ℕ → ℝ) (i : Fin L) (k : ℕ) :
    let e := (finRotate L).symm
    let X := crossoverFilteredInnovation e (Finset.range L) w
    let μ := Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)
    (∫ x, X x ((e^k) i)*X x i ∂μ) = crossoverScalarFilterLagCovariance L w k := by
  intro e X μ
  rw [integral_crossoverFilteredScalar_mul w ((e^k) i) i,crossoverScalarFilterDual_covariance]
  change (∑ j : Fin L, w (((e^k) i)-j).val*w (i-j).val)=_
  have hRot : (e^k) i=i-(Fin.ofNat L k) := finRotate_symm_pow_apply_sub_cast k i
  let p : Equiv.Perm (Fin L) := (Equiv.neg (Fin L)).trans (Equiv.addLeft ((e^k) i))
  have hp (j : Fin L) : p j=(e^k) i-j := by simp [p,sub_eq_add_neg]
  have hEq (j : Fin L) : i-j=p j+(Fin.ofNat L k) := by rw [hp,hRot]; abel
  simp only [hEq,← hp]
  rw [Equiv.sum_comp p (fun j : Fin L ↦ w j.val*w (j+(Fin.ofNat L k)).val)]
  have h (j : Fin L) : (j+(Fin.ofNat L k)).val=(j.val+k)%L := by
    rw [Fin.val_add,Fin.val_ofNat]
    exact (Nat.add_mod_mod _ _ _)
  simp only [h,crossoverScalarFilterLagCovariance]
  exact Fin.sum_univ_eq_sum_range (fun j ↦ w j*w ((j+k)%L)) L

theorem crossoverScalarFilterLagCovariance_pinned {L : ℕ} [NeZero L] (w : ℕ → ℝ) (k : ℕ) :
    crossoverScalarFilterLagCovariance L (crossoverPinnedScalarFilter L w) k =
      crossoverScalarFilterLagCovariance L w k-(∑ j ∈ Finset.range L, w j)^2/L := by
  let p : Equiv.Perm (Fin L) := Equiv.addRight (Fin.ofNat L k)
  have hp (j : Fin L) : (p j).val=(j.val+k)%L := by
    change (j+(Fin.ofNat L k)).val=_
    rw [Fin.val_add,Fin.val_ofNat]
    exact Nat.add_mod_mod _ _ _
  let S := ∑ j ∈ Finset.range L, w j
  let m := S/(L:ℝ)
  have hS : (∑ j : Fin L, w j.val)=S := Fin.sum_univ_eq_sum_range w L
  have hT (f : ℕ → ℝ) :
      crossoverScalarFilterLagCovariance L f k=∑ j : Fin L, f j.val*f (p j).val := by
    simp only [crossoverScalarFilterLagCovariance,hp]
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ f j*f ((j+k)%L)) L).symm
  rw [hT,hT]
  change (∑ j : Fin L, (w j.val-m)*(w (p j).val-m))=_
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Equiv.sum_comp p (fun j : Fin L ↦ w j.val),hS]
  change _ - m*S-(S*m-(L:ℝ)*m*m) = _
  unfold m
  have hL : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp
  ring

theorem crossoverScalarFilterLagCovariance_AR (q : ℝ) {L k : ℕ} (hk : k≤L) (_hL : 0<L) :
    let r := crossoverScalarARParameter q
    let b := (Real.sqrt (crossoverScalarARScale q))⁻¹*(1-r^L)⁻¹
    crossoverScalarFilterLagCovariance L (crossoverScalarARWeight q L) k =
      b^2*(r^k*(∑ j ∈ Finset.range (L-k), (r^2)^j)+r^(L-k)*(∑ j ∈ Finset.range k, (r^2)^j)) := by
  intro r b
  change (∑ j ∈ Finset.range L, (b*r^j)*(b*r^((j+k)%L)))=_
  rw [show Finset.range L=Finset.range ((L-k)+k) from congrArg Finset.range (Nat.sub_add_cancel hk).symm,
    Finset.sum_range_add]
  have hS (j) (hj : j∈Finset.range (L-k)) :
      (b*r^j)*(b*r^((j+k)%L))=b^2*(r^k*(r^2)^j) := by
    have hJ := Finset.mem_range.mp hj
    rw [Nat.mod_eq_of_lt (by omega),pow_add,pow_right_comm r 2 j]
    ring
  have hT (j) (hj : j∈Finset.range k) :
      (b*r^(L-k+j))*(b*r^((L-k+j+k)%L))=b^2*(r^(L-k)*(r^2)^j) := by
    have hJ := Finset.mem_range.mp hj
    have hMod : (L-k+j+k)%L=j := by
      rw [show L-k+j+k=j+L by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [hMod,pow_add,pow_right_comm r 2 j]
    ring
  rw [Finset.sum_congr rfl hS,Finset.sum_congr rfl hT]
  simp only [← Finset.mul_sum]
  ring

theorem crossoverScalarFilterLagCovariance_AR_eq_variance (q : ℝ) (l k : ℕ) (hk : k≤l+1)
    (hr : |crossoverScalarARParameter q|<1) :
    let r := crossoverScalarARParameter q
    let w := crossoverScalarARWeight q (l+1)
    crossoverScalarFilterLagCovariance (l+1) w k =
      crossoverScalarFilterVariance (l+1) w*((r^k+r^(l+1-k))/(1+r^(l+1))) := by
  intro r w
  have hr' : |r^(l+1)|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hr (by omega)
  have hD : 0<1-r^2 := by
    rw [← sq_abs]
    exact sub_pos.mpr (by simpa only [one_pow] using pow_lt_one₀ (abs_nonneg r) hr (by decide : (2:ℕ)≠0))
  have hP : 0<1+r^(l+1) := by linarith only [(abs_lt.mp hr').1]
  have he (m : ℕ) : (∑ j ∈ Finset.range m, (r^2)^j)=(1-(r^2)^m)/(1-r^2) :=
    (eq_div_iff hD.ne').mpr (geom_sum_mul_neg _ _)
  let b := (Real.sqrt (crossoverScalarARScale q))⁻¹*(1-r^(l+1))⁻¹
  have hLag : crossoverScalarFilterLagCovariance (l+1) w k=
      b^2*(r^k*(∑ j ∈ Finset.range (l+1-k), (r^2)^j)+r^(l+1-k)*(∑ j ∈ Finset.range k, (r^2)^j)) :=
    crossoverScalarFilterLagCovariance_AR q hk (Nat.succ_pos l)
  have hVar : crossoverScalarFilterVariance (l+1) w=b^2*∑ j ∈ Finset.range (l+1), (r^2)^j :=
    crossoverScalarFilterVariance_AR q l
  rw [hLag,hVar,mul_assoc]
  rw [he (l+1-k),he k,he (l+1)]
  simp only [pow_right_comm r 2]
  have hFactor : r^(l+1)=r^k*r^(l+1-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [hFactor] at hP ⊢
  congr 1
  generalize hx : r^k=x at hP ⊢
  generalize hy : r^(l+1-k)=y at hP ⊢
  generalize hs : 1-r^2=s at hD ⊢
  field_simp [hD.ne',hP.ne']
  ring

private theorem tendsto_crossoverScalarAR_power_zero {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → ℝ) (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (t : ℕ → ℕ) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n ↦ (crossoverScalarARParameter (q n))^(t n)) atTop (𝓝 0) := by
  let r := 1-δ/2
  have hr : 0≤r := by unfold r; linarith only [hδ₁]
  have hr' : r<1 := by unfold r; linarith only [hδ]
  have hU := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp ht
  have hD := hU.neg
  rw [neg_zero] at hD
  have he : ∀ᶠ n in atTop, |(crossoverScalarARParameter (q n))^(t n)|≤r^(t n) := by
    filter_upwards [hBulk] with n hn
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (crossoverScalarAR_coefficients hn.1 hδ hδ₁ hn.2).2.1 _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hD hU
    (he.mono fun _ hn ↦ (abs_le.mp hn).1) (he.mono fun _ hn ↦ (abs_le.mp hn).2)

theorem tendsto_crossoverScalarAR_centeredCorrection {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → ℝ) (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let L (n : ℕ) := l n+1
    Tendsto (fun n ↦ (∑ j ∈ Finset.range (L n), crossoverScalarARWeight (q n) (L n) j)^2/
      (L n:ℝ)) atTop (𝓝 0) := by
  intro L
  let w₀ (n : ℕ) := crossoverScalarARWeight (q n) (L n)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hl
  have hU := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)).const_mul ((12/δ^2)^2)
  rw [mul_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [hBulk] with n hn
    have h := sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2
      (Nat.succ_pos (l n)) (Nat.zero_le (L n))
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at h
    have hSum := (Finset.abs_sum_le_sum_abs _ _).trans h
    change (∑ j ∈ Finset.range (L n), w₀ n j)^2/(L n:ℝ)≤_
    rw [div_eq_mul_inv,← sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hSum _) (by positivity)

theorem tendsto_crossoverScalarAR_pinned_lag_covariance
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (k : ℕ) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    Tendsto (fun n ↦ crossoverScalarFilterLagCovariance (L n) (w n) k) atTop
      (𝓝 ((crossoverScalarARParameter q₀)^k*crossoverScalarInfiniteVariance q₀)) := by
  intro L w
  let V := crossoverScalarInfiniteVariance q₀
  let r (n : ℕ) := crossoverScalarARParameter (q n)
  let r₀ := crossoverScalarARParameter q₀
  let w₀ (n : ℕ) := crossoverScalarARWeight (q n) (L n)
  let S (n : ℕ) := (∑ j ∈ Finset.range (L n), w₀ n j)^2/(L n:ℝ)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hl
  have hK : Tendsto (fun n ↦ L n-k) atTop atTop :=
    tendsto_atTop.2 fun b ↦ ((tendsto_atTop.1 hL) (b+k)).mono fun n hn ↦ by omega
  have hr : Tendsto r atTop (𝓝 r₀) :=
    (continuousAt_crossoverScalarARParameter h₀ hδ hδ₁ h₀').tendsto.comp hq
  have hP := tendsto_crossoverScalarAR_power_zero hδ hδ₁ q hBulk L hL
  have hQ := tendsto_crossoverScalarAR_power_zero hδ hδ₁ q hBulk (fun n ↦ L n-k) hK
  have hR : Tendsto (fun n ↦ ((r n)^k+(r n)^(L n-k))/(1+(r n)^(L n))) atTop (𝓝 (r₀^k)) := by
    have h := ((hr.pow k).add hQ).div (hP.const_add 1) (by norm_num : (1:ℝ)+0≠0)
    change Tendsto (fun n ↦ ((r n)^k+(r n)^(L n-k))/(1+(r n)^(L n))) atTop
      (𝓝 ((r₀^k+0)/(1+0))) at h
    simpa only [add_zero,div_one] using h
  have hS : Tendsto S atTop (𝓝 0) :=
    tendsto_crossoverScalarAR_centeredCorrection hδ hδ₁ q hBulk l hl
  have hVar := ((tendsto_crossoverScalarAR_pinned_covariance hδ hδ₁ h₀ h₀' q hq hBulk l hl).1.add hS)
  have hBase : Tendsto (fun n ↦ crossoverScalarFilterVariance (L n) (w₀ n)) atTop (𝓝 V) := by
    simpa only [add_zero] using hVar.congr (fun n ↦ by
      change crossoverScalarFilterVariance (L n) (w n)+S n=crossoverScalarFilterVariance (L n) (w₀ n)
      rw [crossoverScalarFilterVariance_pinned (Nat.succ_pos _)]
      exact sub_add_cancel _ _)
  have h := (hBase.mul hR).sub hS
  rw [sub_zero,mul_comm] at h
  refine h.congr' ?_
  filter_upwards [hBulk,(tendsto_atTop.1 hL) k] with n hn hk
  have hr' : |r n|<1 := (crossoverScalarAR_coefficients hn.1 hδ hδ₁ hn.2).2.1.trans_lt
    (sub_lt_self _ (half_pos hδ))
  change crossoverScalarFilterVariance (L n) (w₀ n)*
    (((r n)^k+(r n)^(L n-k))/(1+(r n)^(L n)))-S n = _
  let : NeZero (L n) := ⟨Nat.succ_ne_zero _⟩
  rw [crossoverScalarFilterLagCovariance_pinned,
    crossoverScalarFilterLagCovariance_AR_eq_variance (q n) (l n) k hk hr']

theorem tendsto_crossoverScalarAR_lag_covariance
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (k : ℕ) :
    let L (n : ℕ) := l n+1
    Tendsto (fun n ↦ crossoverScalarFilterLagCovariance (L n) (crossoverScalarARWeight (q n) (L n)) k) atTop
      (𝓝 ((crossoverScalarARParameter q₀)^k*crossoverScalarInfiniteVariance q₀)) := by
  intro L
  have h := (tendsto_crossoverScalarAR_pinned_lag_covariance hδ hδ₁ h₀ h₀' q hq hBulk l hl k).add
    (tendsto_crossoverScalarAR_centeredCorrection hδ hδ₁ q hBulk l hl)
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  let : NeZero (L n) := ⟨Nat.succ_ne_zero _⟩
  let w := crossoverScalarARWeight (q n) (L n)
  change crossoverScalarFilterLagCovariance (L n) (crossoverPinnedScalarFilter (L n) w) k+
    (∑ j ∈ Finset.range (L n), w j)^2/(L n:ℝ)=_
  rw [crossoverScalarFilterLagCovariance_pinned,sub_add_cancel]

end NHBandPoisson
