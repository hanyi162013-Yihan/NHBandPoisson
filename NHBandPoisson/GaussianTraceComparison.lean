module

public import NHBandPoisson.PinnedTraceLocality
public import NHBandPoisson.WeightedTraceExponentialLocality
public import NHBandPoisson.GaussianRowExpMoment
public import NHBandPoisson.GaussianPinnedIntervalSample

/-! The weighted trace comparison from four spatially decaying vectors
and small coordinate differences under one coupling. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {W ℓ : ℕ}

noncomputable def pinnedVectorsTraceWeight (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (l r : BandVector W ℓ) (p : ℕ) : ℝ :=
  gaussianRowExpFactor W z (fun j : AdjacentRowColumns R a ↦ r j.val) *
    (3*(W:ℝ)*‖(normalizedPinnedOuterProduct R l r).trace‖^2)^p

theorem pinnedVectorsTraceWeight_eq_gaussianPinnedTraceWeight (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (ω : GaussianPinnedSample R a) (p : ℕ) :
    pinnedVectorsTraceWeight R z a (gaussianPinnedSampleLeft R z a ω) (gaussianPinnedSampleRight R z a ω) p =
      gaussianPinnedTraceWeight R ω.1 z a ω.2 p :=
  rfl

theorem gaussianRowExpFactor_reindex {I J : Type*} [Fintype I] [Fintype J]
    (W : ℕ) (z : ℂ) (e : I ≃ J) (f : J → ℂ) :
    gaussianRowExpFactor W z (f ∘ e)=gaussianRowExpFactor W z f := by
  have h : (gaussianRowNorm (f ∘ e))^2=(gaussianRowNorm f)^2 := by
    rw [gaussianRowNorm_sq,gaussianRowNorm_sq]
    exact Equiv.sum_comp e (fun j ↦ ‖f j‖^2)
  rw [gaussianRowExpFactor,gaussianRowExpFactor,
    (sq_eq_sq₀ (gaussianRowNorm_nonneg _) (gaussianRowNorm_nonneg _)).mp h]

set_option maxHeartbeats 700000 in
theorem lintegral_pinnedVectorsTraceWeight_sub_le
    (μ : Measure Ω) (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1) (p : ℕ) (hp : 1≤p) (hp' : p≤2)
    (l r l' r' : Ω → BandVector W ℓ) (a : Site W ℓ) (ha : R a.1 a.1)
    (hl : ∀ ω, l ω a=1) (hr : ∀ ω, r ω a=1) (hl' : ∀ ω, l' ω a=1) (hr' : ∀ ω, r' ω a=1)
    (hL : ∀ i, Measurable (fun ω ↦ l ω i)) (hR : ∀ i, Measurable (fun ω ↦ r ω i))
    (hL' : ∀ i, Measurable (fun ω ↦ l' ω i)) (hR' : ∀ i, Measurable (fun ω ↦ r' ω i))
    (hCard : Fintype.card (AdjacentRowColumns R a)≤4*W)
    {q : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (P h t K : ℝ) (hP : 1≤P) (hh : 0≤h) (ht : 0≤t) (hK : 1≤K) (d : Site W ℓ → ℕ)
    (hSum : (∑ i, Real.exp (-(t/8)*(d i : ℝ)))≤K)
    (hLSp : ∀ i, (∫⁻ ω, scalarSquarePower q (l ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hRSp : ∀ i, (∫⁻ ω, scalarSquarePower q (r ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hLSp' : ∀ i, (∫⁻ ω, scalarSquarePower q (l' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hRSp' : ∀ i, (∫⁻ ω, scalarSquarePower q (r' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hDL : ∀ i, (∫⁻ ω, scalarSquarePower q (l ω i-l' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-h)))
    (hDR : ∀ i, (∫⁻ ω, scalarSquarePower q (r ω i-r' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-h))) :
    (∫⁻ ω, ENNReal.ofReal |pinnedVectorsTraceWeight R z a (l ω) (r ω) p-
      pinnedVectorsTraceWeight R z a (l' ω) (r' ω) p| ∂μ)≤
      ENNReal.ofReal ((3*(W:ℝ))^p*(144*(W:ℝ)^3*P+512*P^4*K^4)*(P*K^8)*Real.exp (-h/16)) := by
  let I := AdjacentRowColumns R a
  let u (ω : Ω) := (normalizedPinnedOuterProduct R (l ω) (r ω)).trace
  let v (ω : Ω) := (normalizedPinnedOuterProduct R (l' ω) (r' ω)).trace
  let b (ω : Ω) (j : I) := r ω j.val
  let b' (ω : Ω) (j : I) := r' ω j.val
  let f (ω : Ω) := gaussianRowExpFactor W z (b ω)
  let g (ω : Ω) := gaussianRowExpFactor W z (b' ω)
  let E := 144*(W:ℝ)^3*P
  let B := 64*P^4*K^4
  let M := P*K^8
  let s := (3*(W:ℝ))^p
  have hF : Measurable f := measurable_gaussianRowExpFactor_comp W z b (fun j ↦ hR j.val)
  have hG : Measurable g := measurable_gaussianRowExpFactor_comp W z b' (fun j ↦ hR' j.val)
  have hU : Measurable u := measurable_normalizedPinnedOuterProduct_trace R l r hL hR
  have hV : Measurable v := measurable_normalizedPinnedOuterProduct_trace R l' r' hL' hR'
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hI (ω : Ω) : 1≤gaussianRowNorm (b ω) := one_le_gaussianRowNorm_of_pin (b ω) ⟨a,ha⟩ (hr ω)
  have hI' (ω : Ω) : 1≤gaussianRowNorm (b' ω) := one_le_gaussianRowNorm_of_pin (b' ω) ⟨a,ha⟩ (hr' ω)
  have hExp : (∫⁻ ω, ENNReal.ofReal (|f ω-g ω|^2) ∂μ)≤ENNReal.ofReal (E*Real.exp (-h)) := by
    refine (lintegral_gaussianRowExpFactor_sub_sq_le μ hW z hz b b' (fun j ↦ hR j.val) (fun j ↦ hR' j.val)
      hI hI' hq (by linarith) _ (fun j ↦ hDR j.val)).trans ?_
    refine (mul_le_mul_left (mul_le_mul_right (by exact_mod_cast hCard :
      (Fintype.card I:ℝ≥0∞)≤((4*W:ℕ):ℝ≥0∞)) _) _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast (4*W),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold E
    push_cast
    ring
  have hSum' := (sum_exp_decay_decreasing d (show t/8≤t/4 by linarith)).trans hSum
  have hDif : (∫⁻ ω, ENNReal.ofReal (‖u ω-v ω‖^2) ∂μ)≤ENNReal.ofReal (B*Real.exp (-h/8)) :=
    lintegral_ofReal_normalizedTrace_sub_sq_le μ R l r l' r' a ha hl hr hl' hr' hL hR hL' hR'
      hq hq' P h t K hP ht hK d hSum' hLSp hRSp hLSp' hRSp' hDL hDR
  have hUm (n : ℕ) (hn : 0<n) (hn' : n≤8) : (∫⁻ ω, ENNReal.ofReal (‖u ω‖^n) ∂μ)≤ENNReal.ofReal M :=
    lintegral_ofReal_normalizedTrace_pow_le_spatial μ R l r a ha hl hr hL hR hq.le hq' P t K hP ht hK
      d hSum hLSp hRSp hn hn'
  have hVm (n : ℕ) (hn : 0<n) (hn' : n≤8) : (∫⁻ ω, ENNReal.ofReal (‖v ω‖^n) ∂μ)≤ENNReal.ofReal M :=
    lintegral_ofReal_normalizedTrace_pow_le_spatial μ R l' r' a ha hl' hr' hL' hR' hq.le hq' P t K hP ht hK
      d hSum hLSp' hRSp' hn hn'
  have hB : 1≤B := by
    unfold B
    have hP4 : 1≤P^4 := one_le_pow₀ hP
    have hK4 : 1≤K^4 := one_le_pow₀ hK
    calc
      _ ≤ (64*1*1:ℝ) := by norm_num
      _ ≤ _ := by gcongr
  have hE : 1≤E := by
    unfold E
    have hW3 : 1≤(W:ℝ)^3 := one_le_pow₀ hw
    calc
      _ ≤ (144*1*1:ℝ) := by norm_num
      _ ≤ _ := by gcongr
  have hM : 1≤M := by simpa [M] using mul_le_mul hP (one_le_pow₀ hK : 1≤K^8) zero_le_one (by positivity)
  have hg (ω : Ω) : 0≤g ω := (gaussianRowExpFactor_pos W z (b' ω)).le
  have hg' (ω : Ω) : g ω≤1 := gaussianRowExpFactor_le_one W z (b' ω)
  have h := lintegral_ofReal_abs_weighted_norm_pow_sub_exp_le μ u v f g
    (k := 2*p) (by omega) (by omega) hU hV hF hG hg hg' E B M h hE hB hM hh hExp hDif hUm hVm
  have hs : 0≤s := by unfold s; positivity
  have hEq (ω : Ω) : pinnedVectorsTraceWeight R z a (l ω) (r ω) p-
      pinnedVectorsTraceWeight R z a (l' ω) (r' ω) p =
      s*(f ω*‖u ω‖^(2*p)-g ω*‖v ω‖^(2*p)) := by
    unfold pinnedVectorsTraceWeight
    change f ω*(3*(W:ℝ)*‖u ω‖^2)^p-g ω*(3*(W:ℝ)*‖v ω‖^2)^p=_
    rw [mul_pow,mul_pow,pow_mul,pow_mul]
    unfold s
    ring
  simp_rw [hEq,abs_mul,abs_of_nonneg hs,ENNReal.ofReal_mul hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hs]
  congr 1
  unfold s E B M
  ring

end NHBandPoisson
