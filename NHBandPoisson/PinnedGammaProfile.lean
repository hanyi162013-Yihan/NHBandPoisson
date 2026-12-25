module

public import NHBandPoisson.LogGammaMassLaw
public import NHBandPoisson.LogProfileJacobian
public import NHBandPoisson.OpenKernelProjectiveLaw

/-! Integrating out the common scale of independent gamma block masses. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem ae_gammaMasses_pos (k ℓ : ℕ) :
    ∀ᵐ μ ∂Measure.pi (fun _ : Fin ℓ ↦ gammaMeasure (k+1) 1), ∀ b, 0 < μ b := by
  rw [← standardGaussianBlockMasses_map]
  have hb : Measurable (blockMass (W := k+1) (ℓ := ℓ)) :=
    measurable_pi_iff.mpr fun b ↦ (continuous_blockMass b).measurable
  have hPos : MeasurableSet {μ : Fin ℓ → ℝ | ∀ b, 0 < μ b} := by
    rw [show {μ : Fin ℓ → ℝ | ∀ b, 0 < μ b} = ⋂ b, (fun μ : Fin ℓ → ℝ ↦ μ b) ⁻¹' Ioi 0
      by ext μ; simp]
    exact MeasurableSet.iInter fun b ↦ (measurable_pi_apply b) measurableSet_Ioi
  rw [ae_map_iff hb.aemeasurable hPos]
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Site (k+1) ℓ)] with v hv
  exact blockMass_pos_of_coords_ne_zero (by omega) v hv

/-- Independent gamma masses have independent logarithms with explicit
density relative to product Lebesgue measure. -/
theorem lintegral_logGammaMasses (k ℓ : ℕ)
    {H : (Fin ℓ → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ μ, H (fun b ↦ Real.log (μ b)) ∂Measure.pi (fun _ : Fin ℓ ↦ gammaMeasure (k+1) 1)) =
      (((k.factorial : ℕ) : ℝ≥0∞)⁻¹)^ℓ *
        ∫⁻ x, ENNReal.ofReal (Real.exp (∑ b, (((k+1 : ℕ) : ℝ)*x b-Real.exp (x b)))) * H x := by
  let L := Fin ℓ
  let c : ℝ≥0∞ := ((k.factorial : ℕ) : ℝ≥0∞)⁻¹
  let f (x : L → ℝ) := ENNReal.ofReal (Real.exp (∑ b, (((k+1 : ℕ) : ℝ)*x b-Real.exp (x b))))
  let : IsProbabilityMeasure (gammaMeasure (k+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)
  have hm : Measurable (fun μ : L → ℝ ↦ fun b ↦ Real.log (μ b)) :=
    measurable_pi_iff.mpr fun b ↦ Real.measurable_log.comp (measurable_pi_apply b)
  rw [← lintegral_map hH hm, Measure.pi_map_pi (fun _ ↦ Real.measurable_log.aemeasurable)]
  simp_rw [map_gammaMeasure_log]
  have hfin (_ : L) : IsFiniteMeasure ((volume : Measure ℝ).withDensity (logGammaMassDensity k)) := by
    rw [← map_gammaMeasure_log]
    infer_instance
  have hD : Measurable (fun x : L → ℝ ↦ ∏ b, logGammaMassDensity k (x b)) :=
    Finset.measurable_fun_prod _ (fun b _ ↦ (measurable_logGammaMassDensity k).comp (measurable_pi_apply b))
  rw [pi_eq_withDensity_prod (fun _ : L ↦ logGammaMassDensity k)
      (fun _ ↦ measurable_logGammaMassDensity k) hfin, lintegral_withDensity_eq_lintegral_mul _ hD hH]
  have he (x : L → ℝ) : (∏ b, logGammaMassDensity k (x b)) = c^ℓ * f x := by
    unfold logGammaMassDensity
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum]
  change (∫⁻ x : L → ℝ, (∏ b, logGammaMassDensity k (x b)) * H x) = _
  simp_rw [he,mul_assoc]
  have hf : Measurable f := by unfold f; fun_prop
  exact lintegral_const_mul _ (hf.mul hH)

noncomputable def pinnedGammaProfileDensity (k n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  let m := (k+1)*(n+1)
  (((k.factorial : ℕ) : ℝ≥0∞)⁻¹)^(n+1) * ((((m-1).factorial : ℕ) : ℝ≥0∞)) *
    ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ) * ∑ j, x j) *
      (∑ b, pinnedProfileMass x b)⁻¹^m)

private theorem exp_log_vector (k n : ℕ) {F : (Fin (n+1) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ μ, F μ ∂Measure.pi (fun _ : Fin (n+1) ↦ gammaMeasure (k+1) 1)) =
      (((k.factorial : ℕ) : ℝ≥0∞)⁻¹)^(n+1) *
        ∫⁻ x : Fin (n+1) → ℝ, ENNReal.ofReal (Real.exp (∑ b,
          (((k+1 : ℕ) : ℝ)*x b-Real.exp (x b)))) * F (fun b ↦ Real.exp (x b)) := by
  let E (x : Fin (n+1) → ℝ) (b : Fin (n+1)) := Real.exp (x b)
  have hE : Measurable E := measurable_pi_iff.mpr fun b ↦
    Real.continuous_exp.measurable.comp (measurable_pi_apply b)
  have hEq : ∀ᵐ μ ∂Measure.pi (fun _ : Fin (n+1) ↦ gammaMeasure (k+1) 1),
      F μ = F (fun b ↦ Real.exp (Real.log (μ b))) := by
    filter_upwards [ae_gammaMasses_pos k (n+1)] with μ hμ
    congr 1
    exact funext fun b ↦ (Real.exp_log (hμ b)).symm
  exact (lintegral_congr_ae hEq).trans (lintegral_logGammaMasses k (n+1) (hF.comp hE))

/-- The pushforward by the vector of log-mass ratios based at the first
block, tested against any scale-invariant mark. -/
theorem lintegral_pinnedGammaProfile (k n : ℕ) {F : (Fin (n+1) → ℝ) → ℝ≥0∞}
    (hF : Measurable F)
    (hScale : ∀ (s : ℝ), 0 < s → ∀ μ, (∀ b, 0 < μ b) → F (s • μ) = F μ) :
    (∫⁻ μ, F μ ∂Measure.pi (fun _ : Fin (n+1) ↦ gammaMeasure (k+1) 1)) =
      ∫⁻ x, pinnedGammaProfileDensity k n x * F (pinnedProfileMass x) := by
  let m := (k+1)*(n+1)
  let c : ℝ≥0∞ := (((k.factorial : ℕ) : ℝ≥0∞)⁻¹)^(n+1)
  let X := Fin n → ℝ
  let D (x : X) := ∑ b, pinnedProfileMass x b
  let L (p : ℝ × X) : Fin (n+1) → ℝ := Fin.cons p.1 p.2
  let K (p : ℝ × X) := ENNReal.ofReal (Real.exp
    (∑ b : Fin (n+1), (((k+1 : ℕ) : ℝ)*L p b-Real.exp (L p b)))) * F (fun b ↦ Real.exp (L p b))
  have hp : ∀ x b, 0 < pinnedProfileMass (k := n) x b := by
    intro x b
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · simp [pinnedProfileMass]
    · exact Real.exp_pos _
  have hD (x : X) : 0 < D x := Finset.sum_pos (fun b _ ↦ hp x b) Finset.univ_nonempty
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
  have hE (p : ℝ × X) : e.symm p = L p := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · change p.1 = L p 0
      simp [L]
    · funext j
      change p.2 j = L p ((0 : Fin (n+1)).succAbove j)
      simp [L]
  have hK : Measurable K := by
    have hC : Measurable L := by
      have hL : (e.symm : ℝ × X → Fin (n+1) → ℝ) = L := funext hE
      rw [← hL]
      exact e.symm.measurable
    have hB (b : Fin (n+1)) : Measurable (fun p : ℝ × X ↦ L p b) :=
      (measurable_pi_apply b).comp hC
    have he (b : Fin (n+1)) : Measurable (fun p : ℝ × X ↦ Real.exp (L p b)) :=
      Real.continuous_exp.measurable.comp (hB b)
    exact ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum _ fun b _ ↦ ((hB b).const_mul _).sub (he b)))).mul
        (hF.comp (measurable_pi_iff.mpr he)))
  have hrep (t : ℝ) (x : X) : (fun b : Fin (n+1) ↦ Real.exp (L (t,x+fun _ ↦ t) b)) =
      Real.exp t • pinnedProfileMass x := by
    funext b
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · simp [L,pinnedProfileMass]
    · change Real.exp (x j + t) = Real.exp t * Real.exp (x j)
      rw [Real.exp_add,mul_comm]
  let G (p : ℝ × X) :=
    ENNReal.ofReal (Real.exp ((m : ℝ)*p.1 - D p.2*Real.exp p.1)) *
      (ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*∑ j, p.2 j)) * F (pinnedProfileMass p.2))
  have hG : Measurable G := by
    have hM : Measurable (fun p : ℝ × X ↦ D p.2) := (continuous_finsetSum _
      (fun b _ ↦ (continuous_apply b).comp continuous_pinnedProfileMass)).measurable.comp measurable_snd
    have hR : Measurable (fun p : ℝ × X ↦ ENNReal.ofReal (Real.exp ((m : ℝ)*p.1 - D p.2*Real.exp p.1))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_fst.const_mul (m : ℝ)).sub (hM.mul (Real.continuous_exp.measurable.comp measurable_fst))))
    have hL : Measurable (fun p : ℝ × X ↦ ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*∑ j, p.2 j))) := by
      fun_prop
    exact hR.mul (hL.mul (hF.comp (continuous_pinnedProfileMass.measurable.comp measurable_snd)))
  have hKG (t : ℝ) (x : X) : K (t,x+fun _ ↦ t) = G (t,x) := by
    unfold K G
    dsimp only [Prod.fst,Prod.snd]
    rw [hrep, hScale _ (Real.exp_pos t) _ (hp x), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    have hsum : (∑ b : Fin (n+1), L (t,x+fun _ ↦ t) b) =
        (n+1 : ℝ)*t + ∑ j, x j := by
      rw [Fin.sum_univ_succ]
      change t + (∑ j : Fin n, (x j+t)) = _
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    have hExp : (∑ b : Fin (n+1), Real.exp (L (t,x+fun _ ↦ t) b)) =
        D x*Real.exp t := by
      rw [show (∑ b : Fin (n+1), Real.exp (L (t,x+fun _ ↦ t) b)) =
          ∑ b, (fun b : Fin (n+1) ↦ Real.exp (L (t,x+fun _ ↦ t) b)) b from rfl, hrep]
      simp [D,Finset.sum_mul,mul_comm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hExp]
    dsimp only [m]
    push_cast
    ring
  rw [exp_log_vector k n hF]
  have hsub (s : Fin (n+1) → ℝ) :
      ENNReal.ofReal (Real.exp (∑ b, (((k+1 : ℕ) : ℝ)*s b-Real.exp (s b)))) *
        F (fun b ↦ Real.exp (s b)) = K (e s) := by
    have hs : L (e s) = s := (hE (e s)).symm.trans (e.symm_apply_apply s)
    unfold K
    rw [hs]
  simp_rw [hsub]
  change c * (∫⁻ s : Fin (n+1) → ℝ, K (e s)) = _
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).lintegral_comp hK]
  change c * (∫⁻ p, K p ∂(volume : Measure ℝ).prod (volume : Measure X)) = _
  rw [lintegral_prod _ hK.aemeasurable]
  have hInner (t : ℝ) : (∫⁻ x, K (t,x)) = ∫⁻ x, G (t,x) := by
    rw [← lintegral_add_right_eq_self (μ := (volume : Measure X)) (f := fun x ↦ K (t,x)) (fun _ ↦ t)]
    exact lintegral_congr (hKG t)
  simp_rw [hInner]
  rw [lintegral_lintegral_swap (f := fun t x ↦ G (t,x)) hG.aemeasurable]
  have hInner' (x : X) :
      (∫⁻ t, G (t,x)) = ENNReal.ofReal ((D x)⁻¹^m) * ((((m-1).factorial : ℕ) : ℝ≥0∞)) *
        (ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*∑ j, x j)) * F (pinnedProfileMass x)) := by
    have hm : m-1+1=m := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n))
    have h := lintegral_logGammaRadial_scale (m-1) (hD x)
    rw [hm] at h
    unfold G
    dsimp only [Prod.fst,Prod.snd]
    have hh : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp ((m : ℝ)*t-D x*Real.exp t))) := by
      fun_prop
    rw [lintegral_mul_const _ hh, h]
  have hI : Measurable (fun x : X ↦ ∫⁻ t, G (t,x)) := by
    have hflip : Measurable (fun q : X × ℝ ↦ G (q.2,q.1)) := by
      change Measurable (G ∘ Prod.swap)
      exact hG.comp measurable_swap
    exact hflip.lintegral_prod_right'
  rw [← lintegral_const_mul c hI]
  apply lintegral_congr
  intro x
  rw [hInner']
  unfold pinnedGammaProfileDensity
  dsimp only
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  change c * _ = c * _ * (_ * ENNReal.ofReal ((D x)⁻¹^m)) * _
  ac_rfl

end NHBandPoisson
