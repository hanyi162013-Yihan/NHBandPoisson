module

public import NHBandPoisson.CrossoverCriticalFramePrefix
public import NHBandPoisson.CrossoverCriticalGreedyMoments
public import NHBandPoisson.CrossoverCriticalFrameQuarticMoment
public import NHBandPoisson.GinibrePhysicalFrameEnvelopeMoments

/-! The true positive-frame law controls the height, Jacobian, greedy
count and quartic losses left after triangular integration. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "U[" k "," n "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

theorem exists_ginibrePhysicalSchurFrameEnvelope_le_exp_transfer (k : ℕ) :
    ∃ C > (0:ℝ), ∃ p : ℕ, ∀ {n : ℕ} (x : U[k,n]),
      ginibrePhysicalSchurFrameEnvelope x≤C*Real.exp (p*ginibreFrameTangentDisjointTransferLog 1 x) := by
  obtain ⟨A,hA,H⟩ := exists_ginibrePhysicalSchurFrameEnvelope_le k
  let p := (4*(k+1)+1)*(k+1)+4*Fintype.card (FlagLowerEntry (k+1))
  let c := 1+2*(k+1:ℝ)
  refine ⟨A*c^p,by positivity,p,?_⟩
  intro n x
  let d := ginibreFrameTangentDisjointTransferLog 1 x
  have hd : 1≤Real.exp d := Real.one_le_exp_iff.mpr (ginibreFrameClosedDisjointTransferLog_nonneg _ _)
  have h := ginibreFrameActualPrefixDeviation_le_exp_transfer x
  refine (H x).trans ?_
  calc
    _ ≤ A*(c*Real.exp d)^p := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply pow_le_pow_left₀ _ _ p
      · have h₀ := ginibreFrameActualPrefixDeviation_nonneg x
        positivity
      · dsimp only [c]
        nlinarith only [hd,mul_le_mul_of_nonneg_left h (show 0≤(k+1:ℝ) by positivity)]
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; ring

private theorem ennreal_mul_le_add_sq (a b : ℝ≥0∞) : a*b≤a^2+b^2 := by
  rcases le_total a b with h | h
  · calc
      _ ≤ b*b := mul_le_mul' h le_rfl
      _ = b^2 := (sq b).symm
      _ ≤ _ := le_add_of_nonneg_left zero_le
  · calc
      _ ≤ a*a := mul_le_mul' le_rfl h
      _ = a^2 := (sq a).symm
      _ ≤ _ := le_add_of_nonneg_right zero_le

set_option maxHeartbeats 4100000 in
theorem exists_lintegral_ginibrePhysicalSchurFrameEnvelope_le_of_ratio_le
    {δ D : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (k : ℕ) {m : ℝ≥0∞} (hm : m≠0) :
    ∃ τ : ℝ, 0<τ ∧ ∀ (p : ℕ) {A B : ℝ}, 0≤A → 0≤B →
      ∃ (ε₀ : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ C≠⊤ ∧ ∀ {n W : ℕ}, 3≤n+1 → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤D →
        m≤ginibreFrameTrueTangentMeasure k n W q Set.univ →
        (∫⁻ x : U[k,n] in ginibreFrameClippingBox ε,
          ENNReal.ofReal ((ginibrePhysicalSchurFrameEnvelope x)^p*
            Real.exp (A*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)+
              B*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
            ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤C := by
  obtain ⟨ε₁,τ,hε₁,hτ,Hcut⟩ :=
    exists_lintegral_exp_ginibreFrameTangentGreedyIntervalCount_le_of_ratio_le hδ hδ' hD k hm
  obtain ⟨ε₂,F,a,b,hε₂,hF,ha,hb,Htransfer⟩ :=
    exists_lintegral_exp_ginibreFrameTrueTransfer_le_of_ratio_le (D:=D) hδ hδ' k hm
  obtain ⟨c,hc,q₀,Hheight⟩ := exists_ginibrePhysicalSchurFrameEnvelope_le_exp_transfer k
  refine ⟨τ,hτ,?_⟩
  intro p A B hA hB
  let p₀ := p*4
  let u := (p₀:ℝ)*(q₀:ℝ)
  have hu : 0≤u := by dsimp only [u]; positivity
  obtain ⟨G,hG,HG⟩ := Hcut (4*A) (by positivity)
  obtain ⟨ε₃,hε₃,Q,hQ,HQ⟩ :=
    exists_lintegral_trueFrame_clipped_quartic_le_of_ratio_le k (D:=D) hδ hδ' (A:=2*B) (by positivity) hm
  let R := ENNReal.ofReal (c^p₀)*(F*ENNReal.ofReal (Real.exp (a*u*Real.sqrt D+b*u^2*D)))
  have hR : R≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hF ENNReal.ofReal_ne_top)
  refine ⟨min ε₁ (min ε₂ ε₃),R+G+Q,lt_min hε₁ (lt_min hε₂ hε₃),
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hR,hG⟩,hQ⟩,?_⟩
  intro n W hL hW q ε hq hBulk hε hCut hr hMass
  let μ := (ginibreFrameNormalizedTrueTangentMeasure k n W q).restrict (ginibreFrameClippingBox ε)
  let f (x : U[k,n]) := ENNReal.ofReal (Real.exp (u*ginibreFrameTangentDisjointTransferLog 1 x))
  let g (x : U[k,n]) := ENNReal.ofReal (Real.exp ((4*A)*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)))
  let h (x : U[k,n]) := ENNReal.ofReal (Real.exp ((2*B)*(W:ℝ)*ginibreFrameFieldQuartic
    (ginibreFrameClosedTangentField x)))
  have hm₁ : Measurable g := (Real.measurable_exp.comp
    (((measurable_of_countable (fun i : ℕ ↦ (i:ℝ))).comp
      (measurable_ginibreFrameTangentGreedyIntervalCount τ)).const_mul _)).ennreal_ofReal
  have hm₂ : Measurable h := (Real.measurable_exp.comp
    ((measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField).const_mul _)).ennreal_ofReal
  have hF' : (∫⁻ x, f x ∂μ) ≤ F*ENNReal.ofReal (Real.exp (a*u*Real.sqrt D+b*u^2*D)) := by
    refine (Htransfer hL hW hq hBulk hε (hCut.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hr hMass 1 hu).trans ?_
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_one,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (by positivity))
      (mul_le_mul_of_nonneg_left hr (by positivity))
  have hPoint (x : U[k,n]) :
      ENNReal.ofReal ((ginibrePhysicalSchurFrameEnvelope x)^p*
        Real.exp (A*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)+
          B*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))≤
          ENNReal.ofReal (c^p₀)*f x+g x+h x := by
    let y := A*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)
    let z := B*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
    let v := ginibrePhysicalSchurFrameEnvelope x
    have hv : 0≤v := by unfold v ginibrePhysicalSchurFrameEnvelope; positivity
    change ENNReal.ofReal (v^p*Real.exp (y+z))≤_
    rw [Real.exp_add,← mul_assoc,ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hv _) (Real.exp_nonneg _)),
      ENNReal.ofReal_mul (pow_nonneg hv _)]
    let a₀ := ENNReal.ofReal (v^p)
    let a₁ := ENNReal.ofReal (Real.exp y)
    let a₂ := ENNReal.ofReal (Real.exp z)
    change a₀*a₁*a₂≤_
    have hi : a₀*a₁*a₂≤(a₀^2)^2+(a₁^2)^2+a₂^2 := (ennreal_mul_le_add_sq (a₀*a₁) a₂).trans
      (add_le_add (by rw [mul_pow]; exact ennreal_mul_le_add_sq (a₀^2) (a₁^2)) le_rfl)
    have h₀ : (a₀^2)^2≤ENNReal.ofReal (c^p₀)*f x := by
      have h' := pow_le_pow_left₀ hv (Hheight x) p₀
      simp only [a₀,← ENNReal.ofReal_pow (pow_nonneg hv _),← ENNReal.ofReal_pow (sq_nonneg _)]
      rw [← pow_mul,← pow_mul]
      change ENNReal.ofReal (v^p₀)≤_
      refine (ENNReal.ofReal_le_ofReal h').trans_eq ?_
      rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg hc.le _),← Real.exp_nat_mul]
      unfold f u
      rw [mul_assoc]
    have h₁ : (a₁^2)^2=g x := by
      unfold a₁ g y
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,
        ← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have h₂ : a₂^2=h x := by
      unfold a₂ h z
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    exact hi.trans (add_le_add (add_le_add h₀ h₁.le) h₂.le)
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_add_right _ hm₂,lintegral_add_right _ hm₁,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add (add_le_add (mul_le_mul' le_rfl hF') ?_) ?_
  · exact HG hL hW hq hBulk hε (hCut.trans (min_le_left _ _)) hr hMass
  · exact HQ hL hW hq hBulk hε (hCut.trans ((min_le_right _ _).trans (min_le_right _ _))) hr hMass

end NHBandPoisson
