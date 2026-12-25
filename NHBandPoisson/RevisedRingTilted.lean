module

public import NHBandPoisson.GibbsTiltedIncrementBound
public import NHBandPoisson.TheoremOneOne
public import NHBandPoisson.RevisedRingScales

/-! Retain the outside integral in the tilted Gibbs comparison. The
extra exponential controls the marked Jacobian on the discarded cube. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedRing

set_option maxHeartbeats 900000 in
theorem tilted_cube_tail_power {J : ℕ} (hJ : 2 ≤ J)
    {W k : ℕ} (hW : 4≤W) (hLen : 4≤k+1) {q δ η L P : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hq : 0≤q) (hqδ : q≤1-δ)
    (hη : 0≤η) (hη' : η≤1) (hL : 0≤L) (hP : 0≤P) (hGap : L+1<(W:ℝ)/2)
    (hRadius : gibbsIncrementRadius δ W (L+1) ((2*P+((J:ℝ)+1))*Real.log ((W*(k+1):ℕ):ℝ))≤min η 1)
    {H : RingIncrements (k+1) → ℝ} {F : RingIncrements (k+1) → ℝ≥0∞}
    (hH : Measurable H) (hF : Measurable F)
    (hLip : ∀ y u, H y-H u≤L*∑ i, |y.val i-u.val i|)
    (hFG : ∀ y, F y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*gibbsWeight q W H y)
    (hGF : ∀ y∈incrementCube (k+1) η,
      gibbsWeight q W H y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*F y) :
    (∫⁻ y in (incrementCube (k+1) η)ᶜ, ENNReal.ofReal (Real.exp ‖y.val‖)*F y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal (8*Real.exp 1*(W:ℝ)⁻¹^J)*
        ∫⁻ y, F y ∂pinnedIncrementMeasure k := by
  let N := ((W*(k+1):ℕ):ℝ)
  let D := 2*P+((J:ℝ)+1)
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
  have hSmall : 2*a*a*c≤4/N^J := by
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
      _ = 4*N^(-(J:ℝ)) := by
        rw [← Real.rpow_add hN₀,← Real.rpow_add hN₀,← Real.rpow_add hN₀]
        have hD : P+P+1+(-D)=-(J:ℝ) := by unfold D; ring
        rw [hD]
      _ = 4/N^J := by
        rw [Real.rpow_neg hN₀.le,Real.rpow_natCast,div_eq_mul_inv]
  have hθ : 4/N^J≤1/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hs := (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hN 2).trans (pow_le_pow_right₀ hN₁ hJ)
    linarith only [hs]
  have hcHalf : c≤1/2 := by
    have h : c≤2*a*a*c := by
      exact le_mul_of_one_le_left hc (by nlinarith [sq_nonneg (a-1)])
    exact h.trans (hSmall.trans hθ)
  have hFin : (∫⁻ y, G' y ∂μ)≠⊤ :=
    gibbsWeight_lintegral_ne_top k hq (by linarith) hW'.le hGap hH' hLip'
  let F' (y : RingIncrements (k+1)) := ENNReal.ofReal (Real.exp ‖y.val‖)*F y
  have hF' : Measurable F' :=
    (ENNReal.measurable_ofReal.comp measurable_subtype_coe.norm.exp).mul hF
  have hG' : Measurable G' := measurable_gibbsWeight q W hH'
  have hFG' (y) : F' y ≤ ENNReal.ofReal a*G' y := by
    rw [hTilt]
    refine (mul_le_mul' le_rfl (hFG y)).trans_eq ?_
    unfold G a N
    ac_rfl
  have hGF' (y) (hy : y ∈ incrementCube (k+1) η) : G' y ≤ ENNReal.ofReal a*F' y := by
    rw [hTilt]
    refine (mul_le_mul' le_rfl (hGF y hy)).trans_eq ?_
    unfold F' a N
    ac_rfl
  have hHalf : ENNReal.ofReal (1/2)=(2:ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  have hGout : (∫⁻ y in (incrementCube (k+1) η)ᶜ, G' y ∂μ)≤(2:ℝ≥0∞)⁻¹*(∫⁻ y, G' y ∂μ) := by
    rw [← hHalf]
    exact hOut.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcHalf) le_rfl)
  have hTail := lintegral_tail_le_of_local_comparison μ hF' hG' (measurableSet_incrementCube _ _)
    hFG' hGF' hFin hGout hOut
  have hTot := lintegral_expNorm_le_of_tilted_comparison (k:=k) (a:=a) (c:=c) (G:=G)
    hη ha₀ hc (hSmall.trans hθ) hcHalf hF (measurable_gibbsWeight q W hH) hFG hGF
    (by simpa only [hTilt] using hFin) (by simpa only [hTilt] using hOut)
  refine hTail.trans ((mul_le_mul' le_rfl hTot).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hWN : (W:ℝ) ≤ N := by unfold N; exact_mod_cast Nat.le_mul_of_pos_right W (by omega)
  calc
    _ ≤ 4/(W:ℝ)^J * (2*Real.exp 1) := by
      apply mul_le_mul (hSmall.trans _) _ (by positivity) (by positivity) <;> gcongr
    _ = _ := by rw [inv_pow]; ring

theorem tilted_cube_tail
    {W k : ℕ} (hW : 4≤W) (hLen : 4≤k+1) {q δ η L P : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hq : 0≤q) (hqδ : q≤1-δ)
    (hη : 0≤η) (hη' : η≤1) (hL : 0≤L) (hP : 0≤P) (hGap : L+1<(W:ℝ)/2)
    (hRadius : gibbsIncrementRadius δ W (L+1) ((2*P+6)*Real.log ((W*(k+1):ℕ):ℝ))≤min η 1)
    {H : RingIncrements (k+1) → ℝ} {F : RingIncrements (k+1) → ℝ≥0∞}
    (hH : Measurable H) (hF : Measurable F)
    (hLip : ∀ y u, H y-H u≤L*∑ i, |y.val i-u.val i|)
    (hFG : ∀ y, F y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*gibbsWeight q W H y)
    (hGF : ∀ y∈incrementCube (k+1) η,
      gibbsWeight q W H y≤ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)*F y) :
    (∫⁻ y in (incrementCube (k+1) η)ᶜ, ENNReal.ofReal (Real.exp ‖y.val‖)*F y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal (8*Real.exp 1*(W:ℝ)⁻¹^5)*
        ∫⁻ y, F y ∂pinnedIncrementMeasure k := by
  exact tilted_cube_tail_power (by decide : 2 ≤ (5:ℕ)) hW hLen hδ hδ' hq hqδ hη hη' hL hP
    hGap (by rw [show ((5:ℕ):ℝ)+1=6 by norm_num]; exact hRadius) hH hF hLip hFG hGF

end NHBandPoisson.RevisedRing
