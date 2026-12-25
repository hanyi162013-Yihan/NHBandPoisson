module

public import NHBandPoisson.IncrementNorm

/-! The reference-weight exit argument controls the exponential of
the maximum increment. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 900000 in
theorem lintegral_expNorm_le_of_tilted_comparison_sharp
    {k : ℕ} {η a c θ : ℝ} (hη : 0≤η) (ha : 0≤a)
    (hSmall : 2*a*a*c≤θ) (hθ : 0≤θ) (hθ₁ : θ<1) (hcHalf : c≤1/2)
    {F G : RingIncrements (k+1) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hFG : ∀ y, F y≤ENNReal.ofReal a*G y)
    (hGF : ∀ y∈incrementCube (k+1) η, G y≤ENNReal.ofReal a*F y)
    (hFin : (∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*G y ∂pinnedIncrementMeasure k)≠⊤)
    (hOut : (∫⁻ y in (incrementCube (k+1) η)ᶜ,
      ENNReal.ofReal (Real.exp ‖y.val‖)*G y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal c*∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*G y ∂pinnedIncrementMeasure k) :
    (∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*F y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal (Real.exp η/(1-θ))*∫⁻ y, F y ∂pinnedIncrementMeasure k := by
  let μ := pinnedIncrementMeasure k
  let s := incrementCube (k+1) η
  let P (y : RingIncrements (k+1)) := ENNReal.ofReal (Real.exp ‖y.val‖)
  let F' (y : RingIncrements (k+1)) := P y*F y
  let G' (y : RingIncrements (k+1)) := P y*G y
  let Z := ∫⁻ y, F' y ∂μ
  let t := ENNReal.ofReal θ
  have hs : MeasurableSet s := measurableSet_incrementCube _ _
  have hP : Measurable P := ENNReal.measurable_ofReal.comp measurable_subtype_coe.norm.exp
  have hF' : Measurable F' := hP.mul hF
  have hG' : Measurable G' := hP.mul hG
  have hFG' (y : RingIncrements (k+1)) : F' y≤ENNReal.ofReal a*G' y := by
    refine (mul_le_mul' le_rfl (hFG y)).trans_eq ?_
    unfold G'
    ac_rfl
  have hGF' (y : RingIncrements (k+1)) (hy : y∈s) : G' y≤ENNReal.ofReal a*F' y := by
    refine (mul_le_mul' le_rfl (hGF y hy)).trans_eq ?_
    unfold F'
    ac_rfl
  have hZ : Z≠⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := a)) hFin) ?_
    unfold Z
    rw [← lintegral_const_mul _ hG']
    exact lintegral_mono hFG'
  have hHalf : ENNReal.ofReal (1/2)=(2:ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  have hGout : (∫⁻ y in sᶜ, G' y ∂μ)≤(2:ℝ≥0∞)⁻¹*(∫⁻ y, G' y ∂μ) := by
    rw [← hHalf]
    exact hOut.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcHalf) le_rfl)
  have hTail := lintegral_tail_le_of_local_comparison μ hF' hG' hs hFG' hGF' hFin hGout hOut
  have hSmall' : (2:ℝ≥0∞)*ENNReal.ofReal a*ENNReal.ofReal a*ENNReal.ofReal c≤t := by
    unfold t
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hSmall
  have hOutside : (∫⁻ y in sᶜ, F' y ∂μ)≤t*Z := hTail.trans (mul_le_mul' hSmall' le_rfl)
  have hInside : (∫⁻ y in s, F' y ∂μ)≤ENNReal.ofReal (Real.exp η)*(∫⁻ y, F y ∂μ) := by
    calc
      _ ≤ ∫⁻ y in s, ENNReal.ofReal (Real.exp η)*F y ∂μ := by
        apply setLIntegral_mono' hs
        intro y hy
        have hM := (incrementNorm_le_iff_mem_cube hη y).mpr hy
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hM)) le_rfl
      _ ≤ _ := by rw [lintegral_const_mul _ hF]; exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  have hTot : Z≤t*Z+ENNReal.ofReal (Real.exp η)*(∫⁻ y, F y ∂μ) := by
    calc
      Z = (∫⁻ y in sᶜ, F' y ∂μ)+(∫⁻ y in s, F' y ∂μ) := by
        rw [add_comm,lintegral_add_compl F' hs]
      _ ≤ _ := add_le_add hOutside hInside
  let u := ENNReal.ofReal (1-θ)
  have hu : 0<1-θ := sub_pos.mpr hθ₁
  have hsum : t+u=1 := by
    unfold t u
    rw [← ENNReal.ofReal_add hθ hu.le,show θ+(1-θ)=1 by ring,ENNReal.ofReal_one]
  have hAdd : t*Z+u*Z=Z := by rw [← add_mul,hsum,one_mul]
  have hRemain : u*Z≤ENNReal.ofReal (Real.exp η)*(∫⁻ y, F y ∂μ) :=
    ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) (hAdd.le.trans hTot)
  change Z≤_
  calc
    _ = u⁻¹*(u*Z) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hu) ENNReal.ofReal_ne_top,one_mul]
    _ ≤ u⁻¹*(ENNReal.ofReal (Real.exp η)*(∫⁻ y, F y ∂μ)) := mul_le_mul' le_rfl hRemain
    _ = _ := by
      unfold u
      rw [← mul_assoc,← ENNReal.ofReal_inv_of_pos hu,← ENNReal.ofReal_mul (by positivity),
        mul_comm ((1-θ)⁻¹),← div_eq_mul_inv]

theorem lintegral_expNorm_le_of_tilted_comparison
    {k : ℕ} {η a c : ℝ} (hη : 0≤η) (ha : 0≤a) (_hc : 0≤c)
    (hSmall : 2*a*a*c≤1/2) (hcHalf : c≤1/2)
    {F G : RingIncrements (k+1) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hFG : ∀ y, F y≤ENNReal.ofReal a*G y)
    (hGF : ∀ y∈incrementCube (k+1) η, G y≤ENNReal.ofReal a*F y)
    (hFin : (∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*G y ∂pinnedIncrementMeasure k)≠⊤)
    (hOut : (∫⁻ y in (incrementCube (k+1) η)ᶜ,
      ENNReal.ofReal (Real.exp ‖y.val‖)*G y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal c*∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*G y ∂pinnedIncrementMeasure k) :
    (∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*F y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal (2*Real.exp η)*∫⁻ y, F y ∂pinnedIncrementMeasure k := by
  simpa only [show Real.exp η/(1-1/2)=2*Real.exp η by ring] using
    lintegral_expNorm_le_of_tilted_comparison_sharp hη ha hSmall (by norm_num) (by norm_num) hcHalf
      hF hG hFG hGF hFin hOut

set_option maxHeartbeats 900000 in
theorem lintegral_expNorm_le_of_gibbsComparison_sharp
    {W k : ℕ} (hW : 4≤W) (hLen : 4≤k+1) {q δ η L P : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hq : 0≤q) (hqδ : q≤1-δ)
    (hη : 0≤η) (hL : 0≤L) (hP : 0≤P) (hGap : L+1<(W:ℝ)/2)
    (hRadius : gibbsIncrementRadius δ W (L+1) ((2*P+4)*Real.log ((W*(k+1):ℕ):ℝ))≤min η 1)
    {H : RingIncrements (k+1) → ℝ} {F : RingIncrements (k+1) → ℝ≥0∞}
    (hH : Measurable H) (hF : Measurable F)
    (hLip : ∀ y u, H y-H u≤L*∑ i, |y.val i-u.val i|)
    (hFG : ∀ y, F y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*gibbsWeight q W H y)
    (hGF : ∀ y∈incrementCube (k+1) η,
      gibbsWeight q W H y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*F y) :
    (∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*F y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal (Real.exp η/(1-4/(((W*(k+1):ℕ):ℝ)^3)))*
        ∫⁻ y, F y ∂pinnedIncrementMeasure k := by
  let N := ((W*(k+1):ℕ):ℝ)
  let D := 2*P+4
  let u := D*Real.log N
  let a := N^P
  let c := ((k+1:ℕ):ℝ)*(2*Real.exp (-u))
  let H' (y : RingIncrements (k+1)) := H y+‖y.val‖
  let G := gibbsWeight q W H
  let G' := gibbsWeight q W H'
  let μ := pinnedIncrementMeasure k
  let r := gibbsIncrementRadius δ W (L+1) u
  have hW' : 0<(W:ℝ) := by exact_mod_cast (show 0<W by omega)
  have hN : 4≤N := by unfold N; exact_mod_cast hW.trans (Nat.le_mul_of_pos_right W (by omega))
  have hN₀ : 0<N := by linarith
  have hN₁ : 1≤N := by linarith
  have hL₁ : 0≤L+1 := by linarith
  have hu : 0≤u := mul_nonneg (by unfold D; positivity) (Real.log_nonneg hN₁)
  have ha₀ : 0≤a := by unfold a; positivity
  have ha : 1≤a := Real.one_le_rpow hN₁ hP
  have hc : 0≤c := by unfold c; positivity
  have hH' : Measurable H' := hH.add measurable_subtype_coe.norm
  have hLip' (y v : RingIncrements (k+1)) : H' y-H' v≤(L+1)*∑ i, |y.val i-v.val i| := by
    unfold H'
    have h₁ := hLip y v
    have h₂ := incrementNorm_sub_le_sum_abs y v
    nlinarith only [h₁,h₂]
  have hTilt (y : RingIncrements (k+1)) : G' y=ENNReal.ofReal (Real.exp ‖y.val‖)*G y := by
    unfold G' G gibbsWeight H'
    rw [show -(W:ℝ)*periodicEnergy q y.val+(H y+‖y.val‖)=
      ‖y.val‖+(-(W:ℝ)*periodicEnergy q y.val+H y) by ring,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hRadiusη : r≤η := hRadius.trans (min_le_left _ _)
  have hRadius₁ : r≤1 := hRadius.trans (min_le_right _ _)
  have hAngle : 2*(2*(L+1)/W+Real.sqrt (28*u/W))≤1/4 := by
    have h := (div_le_iff₀ hδ).mp hRadius₁
    change 1000*(2*(L+1)/W+Real.sqrt (28*u/W))≤1*δ at h
    linarith only [h,hδ']
  have hOut : (∫⁻ y in (incrementCube (k+1) η)ᶜ, G' y ∂μ)≤ENNReal.ofReal c*(∫⁻ y, G' y ∂μ) := by
    have h := gibbs_increment_maxTail_le hδ hq hqδ hW' hL₁ (by omega : 2≤k+1) μ hH' hLip' hu hAngle
    refine le_trans (lintegral_mono_set (t := {y : RingIncrements (k+1) | ∃ i, r < |y.val i|}) ?_) ?_
    · intro y hy
      change ¬∀ i, |y.val i|≤η at hy
      push Not at hy
      obtain ⟨i,hi⟩ := hy
      exact ⟨i,hRadiusη.trans_lt hi⟩
    · simpa only [r,gibbsIncrementRadius,c,ENNReal.ofReal_mul (show (0:ℝ)≤((k+1:ℕ):ℝ) by positivity),ENNReal.ofReal_natCast] using h
  have hSmall : 2*a*a*c≤4/N^3 := by
    have hn : ((k+1:ℕ):ℝ)≤N := by unfold N; exact_mod_cast Nat.le_mul_of_pos_left (k+1) (by omega : 0<W)
    have he : Real.exp (-u)=N^(-D) := by
      rw [Real.rpow_def_of_pos hN₀]
      unfold u
      ring_nf
    unfold a c
    rw [he]
    calc
      _ ≤ 2*N^P*N^P*(N*(2*N^(-D))) := by gcongr
      _ = 4*(N^P*N^P*N^(1:ℝ)*N^(-D)) := by rw [Real.rpow_one]; ring
      _ = 4*N^(-(3:ℝ)) := by
        rw [← Real.rpow_add hN₀,← Real.rpow_add hN₀,← Real.rpow_add hN₀]
        have hD : P+P+1+(-D)=-3 := by unfold D; ring
        rw [hD]
      _ = 4/N^3 := by
        rw [Real.rpow_neg hN₀.le,Real.rpow_ofNat,div_eq_mul_inv]
  have hθ : 4/N^3≤1/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hN 3
    linarith only [hcub]
  have hcHalf : c≤1/2 := by
    have h : c≤2*a*a*c := by
      exact le_mul_of_one_le_left hc (by nlinarith [sq_nonneg (a-1)])
    exact h.trans (hSmall.trans hθ)
  have hFin : (∫⁻ y, G' y ∂μ)≠⊤ :=
    gibbsWeight_lintegral_ne_top k hq (by linarith) hW'.le hGap hH' hLip'
  exact lintegral_expNorm_le_of_tilted_comparison_sharp hη ha₀ hSmall (by positivity)
    (hθ.trans_lt (by norm_num)) hcHalf hF
    (measurable_gibbsWeight q W hH) hFG hGF
    (by simpa only [hTilt] using hFin) (by simpa only [hTilt] using hOut)

set_option maxHeartbeats 400000 in
theorem lintegral_expNorm_le_of_gibbsComparison
    {W k : ℕ} (hW : 4≤W) (hLen : 4≤k+1) {q δ η L P : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hq : 0≤q) (hqδ : q≤1-δ)
    (hη : 0≤η) (hL : 0≤L) (hP : 0≤P) (hGap : L+1<(W:ℝ)/2)
    (hRadius : gibbsIncrementRadius δ W (L+1) ((2*P+4)*Real.log ((W*(k+1):ℕ):ℝ))≤min η 1)
    {H : RingIncrements (k+1) → ℝ} {F : RingIncrements (k+1) → ℝ≥0∞}
    (hH : Measurable H) (hF : Measurable F)
    (hLip : ∀ y u, H y-H u≤L*∑ i, |y.val i-u.val i|)
    (hFG : ∀ y, F y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*gibbsWeight q W H y)
    (hGF : ∀ y∈incrementCube (k+1) η,
      gibbsWeight q W H y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*F y) :
    (∫⁻ y, ENNReal.ofReal (Real.exp ‖y.val‖)*F y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal (2*Real.exp η)*∫⁻ y, F y ∂pinnedIncrementMeasure k := by
  refine (lintegral_expNorm_le_of_gibbsComparison_sharp hW hLen hδ hδ' hq hqδ
    hη hL hP hGap hRadius hH hF hLip hFG hGF).trans (mul_le_mul' ?_ le_rfl)
  apply ENNReal.ofReal_le_ofReal
  let N := ((W*(k+1):ℕ):ℝ)
  have hN : 4≤N := by unfold N; exact_mod_cast hW.trans (Nat.le_mul_of_pos_right W (by omega))
  have hN₀ : 0<N := by linarith
  have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hN 3
  have hθ : 4/N^3≤1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hcub])
  change Real.exp η/(1-4/N^3)≤2*Real.exp η
  apply (div_le_iff₀ (by linarith : 0<1-4/N^3)).mpr
  nlinarith only [hθ,Real.exp_pos η]

end NHBandPoisson
