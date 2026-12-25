module

public import NHBandPoisson.GrowingDensityRadialMomentPolynomial
public import Mathlib.Analysis.Calculus.MeanValue

/-! The radial first correction is Lipschitz on the bulk interval when
the two frozen profiles have uniform bounds and Lipschitz estimates. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def growingDensityFrozenMean (b : ℝ→ℤ→ℝ) (q : ℝ) (i : ℤ) : ℝ :=
  ∑' j,growingDensityHessianGreen q (i-j)*b q j

def growingDensityDiskCorrection (v : ℝ→ℝ) (b : ℝ→ℤ→ℝ) (l r : ℤ) (q : ℝ) : ℝ :=
  growingDensityRadialMomentCorrection q (v q) (growingDensityFrozenMean b q l)
    (growingDensityFrozenMean b q r) (growingDensityHessianGreen q 0)
    (growingDensityHessianGreen q (l-r)) (growingDensityHessianGreen q 0)

private theorem summable_growingDensity_integer_geometric {ρ : ℝ} (hρ : 0≤ρ) (hρ₁ : ρ<1) :
    Summable (fun j : ℤ ↦ ρ^j.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.natAbs_neg,Int.natAbs_natCast] using
    And.intro (summable_geometric_of_lt_one hρ hρ₁) (summable_geometric_of_lt_one hρ hρ₁)

private theorem abs_tsum_shifted_mul_le {f : ℤ→ℝ} {ρ A : ℝ} (hρ : 0≤ρ) (hρ₁ : ρ<1) (i : ℤ)
    (h : ∀ j, |f j|≤A*ρ^(i-j).natAbs) :
    |∑' j,f j|≤A*(∑' j : ℤ,ρ^j.natAbs) := by
  let e : ℤ≃ℤ := ⟨fun j ↦ i-j,fun j ↦ i-j,by intro j; change i-(i-j)=j; omega,
    by intro j; change i-(i-j)=j; omega⟩
  let g (j : ℤ) := A*ρ^j.natAbs
  have hg : Summable g := (summable_growingDensity_integer_geometric hρ hρ₁).mul_left _
  have hg' : Summable (g ∘ e) := e.summable_iff.mpr hg
  have hf : Summable (fun j ↦ |f j|) :=
    hg'.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h
  calc
    |∑' j,f j| ≤ ∑' j,|f j| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (show Summable (fun j ↦ ‖f j‖) by simpa only [Real.norm_eq_abs] using hf))
    _ ≤ ∑' j,g (e j) := hf.tsum_le_tsum h hg'
    _ = A*(∑' j : ℤ,ρ^j.natAbs) := by
      rw [e.tsum_eq]
      exact tsum_mul_left

/-- The Green function has a uniformly summable Lipschitz majorant. The
maximum of the decay bases gives a single geometric majorant for both
the Green function and its parameter differences. -/
theorem exists_growingDensityHessianGreen_geometric_lipschitz {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ A > (0:ℝ), ∃ ρ ∈ Ioo (0:ℝ) 1,
      (∀ q∈Icc (0:ℝ) (1-δ),∀ j : ℤ, |growingDensityHessianGreen q j|≤A*ρ^j.natAbs) ∧
      (∀ q∈Icc (0:ℝ) (1-δ),∀ t∈Icc (0:ℝ) (1-δ),∀ j : ℤ,
        |growingDensityHessianGreen t j-growingDensityHessianGreen q j|≤
          A*ρ^j.natAbs*|t-q|) := by
  have hδ₀ : 0≤1-δ := sub_nonneg.mpr hδ₁
  have hδ' : 1-δ<1 := by linarith
  obtain ⟨D,hD,r,hr,hDeriv⟩ := exists_abs_deriv_growingDensityHessianGreen_le hδ₀ hδ'
  let A := max (18/δ) D
  let ρ := max (1-δ/2) r
  have hρ : ρ∈Ioo (0:ℝ) 1 := ⟨hr.1.trans_le (le_max_right _ _),max_lt (by linarith) hr.2⟩
  have hBase : 0≤1-δ/2 := by linarith
  have hMain (q : ℝ) (hq : q∈Icc (0:ℝ) (1-δ)) (j : ℤ) :
      |growingDensityHessianGreen q j|≤A*ρ^j.natAbs :=
    (abs_growingDensityHessianGreen_le hq.1 hδ hδ₁ hq.2 j).trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hBase (le_max_left _ _) _)
        (pow_nonneg hBase _) (hD.le.trans (le_max_right _ _)))
  refine ⟨A,hD.trans_le (le_max_right _ _),ρ,hρ,hMain,?_⟩
  intro q hq t ht j
  have hb (x : ℝ) (hx : x∈Icc (0:ℝ) (1-δ)) :
      ‖deriv (fun y ↦ growingDensityHessianGreen y j) x‖≤A*ρ^j.natAbs := by
    rw [Real.norm_eq_abs]
    exact (hDeriv x hx j).2.trans
      (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hr.1.le (le_max_right _ _) _)
        (pow_nonneg hr.1.le _) (hD.le.trans (le_max_right _ _)))
  simpa only [Real.norm_eq_abs] using
    ((convex_Icc (0:ℝ) (1-δ)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ (hDeriv x hx j).1) hb hq ht)

theorem exists_growingDensityFrozenMean_lipschitz {δ M L : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hM : 0≤M) (hL : 0≤L)
    (b : ℝ→ℤ→ℝ) (hb : ∀ q∈Icc (0:ℝ) (1-δ),∀ i, |b q i|≤M)
    (hbLip : ∀ q∈Icc (0:ℝ) (1-δ),∀ t∈Icc (0:ℝ) (1-δ),∀ i, |b t i-b q i|≤L*|t-q|) :
    ∃ M₁ ≥ (0:ℝ), ∃ L₁ ≥ (0:ℝ),
      (∀ q∈Icc (0:ℝ) (1-δ),∀ i, |growingDensityFrozenMean b q i|≤M₁) ∧
      (∀ q∈Icc (0:ℝ) (1-δ),∀ t∈Icc (0:ℝ) (1-δ),∀ i,
        |growingDensityFrozenMean b t i-growingDensityFrozenMean b q i|≤L₁*|t-q|) := by
  obtain ⟨A,hA,ρ,hρ,hG,hLip⟩ := exists_growingDensityHessianGreen_geometric_lipschitz hδ hδ₁
  let T := ∑' j : ℤ,ρ^j.natAbs
  have hT : 0≤T := tsum_nonneg (fun _ ↦ by positivity [hρ.1.le])
  refine ⟨A*M*T,by positivity,A*(M+L)*T,by positivity,?_,?_⟩
  · intro q hq i
    unfold growingDensityFrozenMean
    refine abs_tsum_shifted_mul_le hρ.1.le hρ.2 i (A:=A*M) ?_
    intro j
    rw [abs_mul]
    exact (mul_le_mul (hG q hq _) (hb q hq j) (abs_nonneg _) (by positivity [hρ.1.le])).trans_eq
      (by ring)
  · intro q hq t ht i
    let fq (j : ℤ) := growingDensityHessianGreen q (i-j)*b q j
    let ft (j : ℤ) := growingDensityHessianGreen t (i-j)*b t j
    have hqS : Summable fq := summable_growingDensityHessianGreen_mul_of_bounded
      hq.1 hδ hδ₁ hq.2 _ (hb q hq) i
    have htS : Summable ft := summable_growingDensityHessianGreen_mul_of_bounded
      ht.1 hδ hδ₁ ht.2 _ (hb t ht) i
    change |(∑' j,ft j)-(∑' j,fq j)|≤_
    rw [← htS.tsum_sub hqS]
    refine (abs_tsum_shifted_mul_le hρ.1.le hρ.2 i (A:=A*(M+L)*|t-q|) ?_).trans_eq (by unfold T; ring)
    intro j
    have heq : ft j-fq j =
        (growingDensityHessianGreen t (i-j)-growingDensityHessianGreen q (i-j))*b t j+
          growingDensityHessianGreen q (i-j)*(b t j-b q j) := by unfold ft fq; ring
    change |ft j-fq j|≤_
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (hLip q hq t ht _) (hb t ht j)
      (abs_nonneg _) (by positivity [hρ.1.le]))
      (mul_le_mul (hG q hq _) (hbLip q hq t ht j)
        (abs_nonneg _) (by positivity [hρ.1.le]))).trans_eq (by ring)

private theorem weighted_profile_lipschitz {q t B L ft fq : ℝ}
    (ht : 0≤t) (ht' : t≤1) (hB : |fq|≤B) (hLip : |ft-fq|≤L*|t-q|) :
    |t*ft-q*fq|≤(B+L)*|t-q| := by
  rw [show t*ft-q*fq=(t-q)*fq+t*(ft-fq) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
    (mul_le_mul ht' hLip (abs_nonneg _) zero_le_one)).trans_eq (by ring)

private theorem radial_ratio_lipschitz {δ q t : ℝ} (hδ : 0<δ)
    (hq : q∈Icc (0:ℝ) (1-δ)) (ht : t∈Icc (0:ℝ) (1-δ)) :
    |t^2/(1-t)-q^2/(1-q)|≤(2/δ^2)*|t-q| := by
  let f (x : ℝ) := x^2/(1-x)
  have hd (x : ℝ) (hx : x∈Icc (0:ℝ) (1-δ)) :
      HasDerivAt f (x*(2-x)/(1-x)^2) x := by
    have hpos : 0<1-x := by linarith [hx.2]
    convert (((hasDerivAt_id x).fun_pow 2).div
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) hpos.ne') using 1
    · rfl
    · simp only [id_eq,Pi.sub_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one,zero_sub]
      ring
  have hb (x : ℝ) (hx : x∈Icc (0:ℝ) (1-δ)) : ‖deriv f x‖≤2/δ^2 := by
    have hpos : 0<1-x := by linarith [hx.2]
    have hx₀ := hx.1
    have hx₁ : x≤1 := by linarith [hx.2]
    rw [(hd x hx).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity [show 0≤2-x by linarith])]
    refine (div_le_div_of_nonneg_right (show x*(2-x)≤2 by nlinarith [sq_nonneg x])
      (sq_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hδ.le (by linarith [hx.2]) 2)
  simpa only [f,Real.norm_eq_abs] using ((convex_Icc (0:ℝ) (1-δ)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (hd x hx).differentiableAt) hb hq ht)

/-- A uniform Lipschitz bound for the first disk correction. Both
incident indices may vary, with the same bound for the entire path. -/
theorem exists_growingDensityDiskCorrection_lipschitz {δ M L : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hM : 0≤M) (hL : 0≤L) (v : ℝ→ℝ) (b : ℝ→ℤ→ℝ)
    (hv : ∀ q∈Icc (0:ℝ) (1-δ), |v q|≤M)
    (hb : ∀ q∈Icc (0:ℝ) (1-δ),∀ i, |b q i|≤M)
    (hvLip : ∀ q∈Icc (0:ℝ) (1-δ),∀ t∈Icc (0:ℝ) (1-δ), |v t-v q|≤L*|t-q|)
    (hbLip : ∀ q∈Icc (0:ℝ) (1-δ),∀ t∈Icc (0:ℝ) (1-δ),∀ i, |b t i-b q i|≤L*|t-q|) :
    ∃ B ≥ (0:ℝ), ∀ (l r : ℤ) (q : ℝ), q∈Icc (0:ℝ) (1-δ) →
      ∀ t∈Icc (0:ℝ) (1-δ), |growingDensityDiskCorrection v b l r t-
        growingDensityDiskCorrection v b l r q|≤B*|t-q| := by
  obtain ⟨M₁,hM₁,L₁,hL₁,hm,hmLip⟩ := exists_growingDensityFrozenMean_lipschitz hδ hδ₁ hM hL b hb hbLip
  obtain ⟨A,hA,ρ,hρ,hG,hG'⟩ := exists_growingDensityHessianGreen_geometric_lipschitz hδ hδ₁
  let B := M+L+2/δ^2+(2/3)*(M₁+L₁)+(2/3)*A
  refine ⟨B,by unfold B; positivity,?_⟩
  intro l r q hq t ht
  have ht' : t≤1 := by linarith [ht.2]
  let m := growingDensityFrozenMean b
  let G := growingDensityHessianGreen
  have hV := weighted_profile_lipschitz ht.1 ht' (hv q hq) (hvLip q hq t ht)
  have hT := radial_ratio_lipschitz hδ hq ht
  have hMprod (i : ℤ) : |t*m t i-q*m q i|≤(M₁+L₁)*|t-q| :=
    weighted_profile_lipschitz ht.1 ht' (hm q hq i) (hmLip q hq t ht i)
  have hGprod (i : ℤ) : |t*G t i-q*G q i|≤(A+A)*|t-q| := by
    have hPow : ρ^i.natAbs≤1 := pow_le_one₀ hρ.1.le hρ.2.le
    have hGi : |G q i|≤A := (hG q hq i).trans (mul_le_of_le_one_right hA.le hPow)
    have hDiff : |G t i-G q i|≤A*|t-q| := (hG' q hq t ht i).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA.le hPow) (abs_nonneg _))
    exact weighted_profile_lipschitz ht.1 ht' hGi hDiff
  let X := t*v t-q*v q
  let Y := t^2/(1-t)-q^2/(1-q)
  let Z := ((t*m t l-q*m q l)-(t*m t r-q*m q r))/3
  let U := (2*(t*G t 0-q*G q 0)+4*(t*G t (l-r)-q*G q (l-r)))/18
  have hEq : growingDensityDiskCorrection v b l r t-growingDensityDiskCorrection v b l r q =
      X-Y+Z-U := by
    unfold growingDensityDiskCorrection growingDensityRadialMomentCorrection X Y Z U m G
    ring
  have hZ : |Z|≤(2/3)*(M₁+L₁)*|t-q| := by
    unfold Z
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hMprod l) (hMprod r)))
      (by norm_num)).trans_eq (by ring)
  have hU : |U|≤(2/3)*A*|t-q| := by
    unfold U
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤18)]
    have h : |2*(t*G t 0-q*G q 0)|+|4*(t*G t (l-r)-q*G q (l-r))|≤
        2*((A+A)*|t-q|)+4*((A+A)*|t-q|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hGprod 0) (by norm_num))
        (mul_le_mul_of_nonneg_left (hGprod (l-r)) (by norm_num))
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans h) (by norm_num)).trans_eq (by ring)
  rw [hEq]
  have hBound := add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hV hT)) hZ)) hU
  exact (abs_sub _ _).trans
    (hBound.trans_eq (by unfold B; ring))

end NHBandPoisson
