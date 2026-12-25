module

public import NHBandPoisson.GinibreConditionalHaarFormMoment
public import NHBandPoisson.GinibreRankOneMassPalmMoment
public import NHBandPoisson.GinibreEigenlineHermitianObservable

/-! The original right one-point Palm eigenline satisfies the wide-band
Hermitian quadratic-form moment estimate at every positive even order. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem ginibreGaussian_scale_le {w l : ℝ} (hw : 0<w) (hl : 1≤l) :
    2/Real.sqrt (w*l)≤2/Real.sqrt w ∧ 2/Real.sqrt w≤2*Real.sqrt (l/w) := by
  have hs : 0<Real.sqrt w := Real.sqrt_pos.mpr hw
  have hwl : w≤w*l := le_mul_of_one_le_right hw.le hl
  refine ⟨div_le_div_of_nonneg_left (by norm_num) hs (Real.sqrt_le_sqrt hwl),?_⟩
  rw [Real.sqrt_div ((zero_lt_one.trans_le hl).le),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hs.le
  have h := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_one] at h
  linarith

set_option maxHeartbeats 8200000 in
theorem exists_ginibreRightPalmHermitian_evenMoment_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (r : ℕ) :
    let p := 2*(r+1)
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η → ∀ a∈bulk δ,
      ∀ (A : BandMatrix (1+n) (l+1)),A.IsHermitian → ‖A‖≤1 →
      let d := crossoverRankOneRingLayout l n
      let q := schurFlagRingPivots d (by omega : 1≤1+n)
      let N := ((1+n:ℕ):ℝ)*(l+1)
      (∫⁻ x,ENNReal.ofReal (|ginibreEigenlineHermitianForm A x.2-A.trace.re/N|^p)
        ∂ginibreRankOneFullHaarPalm d q a)≤C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/(1+n:ℕ)))^p) := by
  intro p
  obtain ⟨W₁,η₁,C₁,hη₁,hC₁,H₁⟩ := exists_ginibreRankOneHaarMassPalm_moment_le hδ hδ' p
  obtain ⟨W₂,η₂,C₂,hη₂,hC₂,H₂⟩ := exists_ginibreRankOneHaarMassPalm_moment_le hδ hδ' (2*p)
  let B (j : ℕ) := (j.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2)))
  let K (j : ℕ) := ENNReal.ofReal ((2:ℝ)^j)*B j
  let S := K p+C₁+K p+C₂+K (2*p)
  let T := ENNReal.ofReal ((10:ℝ)^p)
  have hK (j : ℕ) : K j≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
  have hS : S≠⊤ := by
    unfold S
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hK p,hC₁⟩,hK p⟩,hC₂⟩,hK (2*p)⟩
  refine ⟨max W₁ W₂,min (min η₁ η₂) 1,T*S,lt_min (lt_min hη₁ hη₂) zero_lt_one,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS,?_⟩
  intro l n hL hW hh a ha A hA hContract d q N
  let W := 1+n
  let L := l+1
  let μ := ginibreRankOneHaarMassPalm d q a
  let κ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
  let s := Real.sqrt ((l+1:ℝ)/W)
  let e := ENNReal.ofReal (s^p)
  let f (x : EigenpairMark W L) := ENNReal.ofReal (|ginibreEigenlineHermitianForm A x.2-A.trace.re/N|^p)
  have hf : Measurable f := ((continuous_abs.measurable.comp
    (((continuous_ginibreEigenlineHermitianForm A).measurable.comp measurable_snd).sub_const _)).pow_const _).ennreal_ofReal
  have hh₁ := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh₂ := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hμ,hM₁⟩ := H₁ hL ((le_max_left _ _).trans hW) hh₁ a ha
  have hM₂ := (H₂ hL ((le_max_right _ _).trans hW) hh₂ a ha).2
  let _ : IsProbabilityMeasure μ := hμ
  have hW' : 0<(W:ℝ) := by unfold W; positivity
  have hL' : 1≤(L:ℝ) := by unfold L; exact_mod_cast l.succ_pos
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs₁ : s≤1 := (Real.sqrt_le_sqrt (hh.trans (min_le_right _ _))).trans_eq Real.sqrt_one
  have he : ENNReal.ofReal (s^(2*p))≤e := by
    apply ENNReal.ofReal_le_ofReal
    rw [show 2*p=p+p by omega,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hs _) (pow_le_one₀ hs hs₁)
  obtain ⟨hA₀,hA₁⟩ := ginibreGaussian_scale_le hW' hL'
  have hA₁' : 2/Real.sqrt W≤2*s := by simpa only [s,L,Nat.cast_succ] using hA₁
  have hScale {z : ℝ} (hz : 0≤z) (h : z≤2*s) (j : ℕ) :
      ENNReal.ofReal (z^j)*B j≤K j*ENNReal.ofReal (s^j) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hz h j)) le_rfl).trans_eq ?_
    rw [mul_pow,ENNReal.ofReal_mul (by positivity)]
    unfold K
    ac_rfl
  let G := ENNReal.ofReal ((2/Real.sqrt N)^p)*B p
  let D (j : ℕ) := ENNReal.ofReal ((2/Real.sqrt W)^j)*B j
  have hN : N=(W:ℝ)*(L:ℝ) := by simp only [N,W,L,Nat.cast_succ]
  have hG : G≤K p*e := by
    simpa only [G,e,hN] using hScale (by positivity) (hA₀.trans hA₁') p
  have hD₁ : D p≤K p*e := hScale (by positivity) hA₁' p
  have hD₂ : D (2*p)≤K (2*p)*e :=
    (hScale (by positivity) hA₁' (2*p)).trans (mul_le_mul' le_rfl he)
  let ε := ginibrePhysicalBlockMassDeviation l
  let E₁ (m : Fin L→ℝ) := ENNReal.ofReal (ε m^p)
  let E₂ (m : Fin L→ℝ) := ENNReal.ofReal (ε m^(2*p))
  let F (m : Fin L→ℝ) := ∫⁻ u,f (ginibreEigenlineFromBlockDirections ((a,m),u)) ∂κ
  have hE₁ : Measurable E₁ := ((measurable_ginibrePhysicalBlockMassDeviation l).pow_const _).ennreal_ofReal
  have hE₂ : Measurable E₂ := ((measurable_ginibrePhysicalBlockMassDeviation l).pow_const _).ennreal_ofReal
  have hPoint : ∀ᵐ m ∂μ,F m≤T*(G+E₁ m+D p+E₂ m+D (2*p)) := by
    filter_upwards [ae_ginibreRankOneHaarMassPalm_simplex d q a] with m hm
    have hM (i : Fin L) : |(L:ℝ)*m i-1|≤ε m := by
      simpa only [ε,L,ginibrePhysicalBlockMassDeviation,Real.norm_eq_abs,Nat.cast_succ] using
        (norm_le_pi_norm (fun i : Fin L ↦ (l+1:ℝ)*m i-1) i)
    have H := lintegral_ginibreConditionalHaarForm_moment_le L n r (by omega : 0<L)
    rw [Nat.add_comm n 1] at H
    have h := H A hA hContract m (fun i ↦ (hm.1 i).le) hm.2 (show 0≤ε m from norm_nonneg _) hM
    dsimp only at h
    have hN' : N=((1+n:ℕ):ℝ)*(L:ℝ) := hN
    rw [← hN'] at h
    change (∫⁻ u,ENNReal.ofReal (|ginibreHermitianForm A (ginibreVectorOfBlockMass m u)-A.trace.re/N|^p) ∂κ)≤_
      at h
    have heq : F m=∫⁻ u,ENNReal.ofReal
        (|ginibreHermitianForm A (ginibreVectorOfBlockMass m u)-A.trace.re/N|^p) ∂κ := by
      apply lintegral_congr
      intro u
      unfold f
      rw [ginibreEigenlineHermitianForm_fromBlockDirections]
    rw [heq]
    exact h
  rw [lintegral_ginibreRankOneFullHaarPalm d q a f hf]
  change (∫⁻ m,F m ∂μ)≤(T*S)*e
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_const_mul' _ _ (show T≠⊤ from ENNReal.ofReal_ne_top),mul_assoc]
  apply mul_le_mul' le_rfl
  let g (_ : Fin L→ℝ) := G
  let d₁ (_ : Fin L→ℝ) := D p
  let d₂ (_ : Fin L→ℝ) := D (2*p)
  have hg : Measurable g := measurable_const
  have hd₁ : Measurable d₁ := measurable_const
  change (∫⁻ m,g m+E₁ m+d₁ m+E₂ m+d₂ m ∂μ)≤S*e
  rw [lintegral_add_five μ (e:=d₂) hg hE₁ hd₁ hE₂]
  change ((∫⁻ _ : Fin L→ℝ,G ∂μ)+(∫⁻ m,E₁ m ∂μ)+(∫⁻ _ : Fin L→ℝ,D p ∂μ)+
    (∫⁻ m,E₂ m ∂μ)+(∫⁻ _ : Fin L→ℝ,D (2*p) ∂μ))≤_
  have hConst (c : ℝ≥0∞) : (∫⁻ _ : Fin L→ℝ,c ∂μ)=c :=
    (lintegral_const c).trans (by rw [measure_univ,mul_one])
  rw [hConst G,hConst (D p),hConst (D (2*p))]
  change (∫⁻ m,E₁ m ∂μ)≤C₁*e at hM₁
  have hE₂' : (∫⁻ m,E₂ m ∂μ)≤C₂*e := hM₂.trans (mul_le_mul' le_rfl he)
  exact (add_le_add (add_le_add (add_le_add (add_le_add hG hM₁) hD₁) hE₂') hD₂).trans_eq (by
    simp only [S,add_mul])

end NHBandPoisson
