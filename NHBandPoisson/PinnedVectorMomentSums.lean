module

public import NHBandPoisson.ExponentialMomentSums

/-! Combining a cut estimate with spatial tails before summing
coordinate moments keeps the bounds independent of box length. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {W ℓ : ℕ}

theorem lintegral_scalarSquarePower_sub_le_add
    (μ : Measure Ω) (F G : Ω → ℂ) (hF : Measurable F)
    {q : ℝ} (hq : 0<q) (hq' : q≤1/2) :
    (∫⁻ ω, scalarSquarePower q (F ω-G ω) ∂μ)≤
      (∫⁻ ω, scalarSquarePower q (F ω) ∂μ)+(∫⁻ ω, scalarSquarePower q (G ω) ∂μ) := by
  let a (ω : Ω) := scalarSquarePower q (F ω)
  let b (ω : Ω) := scalarSquarePower q (G ω)
  have ha : Measurable a := (measurable_scalarSquarePower q).comp hF
  change _ ≤ (∫⁻ ω, a ω ∂μ)+(∫⁻ ω, b ω ∂μ)
  rw [← lintegral_add_left ha]
  apply lintegral_mono
  intro ω
  change scalarSquarePower q (F ω-G ω)≤a ω+b ω
  simpa only [sub_eq_add_neg,scalarSquarePower_neg,a,b] using scalarSquarePower_add_le hq hq' (F ω) (-G ω)

theorem expEnvelope_two_bounds {x : ℝ≥0∞} {A B s t : ℝ} (hA : 1≤A) (hB : 1≤B)
    (ha : x≤ENNReal.ofReal (A*Real.exp s)) (hb : x≤ENNReal.ofReal (B*Real.exp t)) :
    x≤ENNReal.ofReal (A*B*Real.exp (s/2+t/2)) := by
  refine (le_halfPower_mul_halfPower_of_le_two ha hb).trans ?_
  refine (mul_le_mul' (ofReal_expEnvelope_root_le A s hA) (ofReal_expEnvelope_root_le B t hB)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0≤A*Real.exp (s/2)),Real.exp_add]
  congr 1
  ring

theorem sum_exp_decay_decreasing (d : I → ℕ) {s t : ℝ} (hst : s≤t) :
    (∑ i, Real.exp (-t*(d i : ℝ)))≤∑ i, Real.exp (-s*(d i : ℝ)) := by
  apply Finset.sum_le_sum
  intro i _
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hst) (Nat.cast_nonneg _)

theorem sumRootCoordinateMoment_le_of_spatial (μ : Measure Ω) (f : Ω → BandVector W ℓ)
    (q P t K : ℝ) (hP : 1≤P) (ht : 0≤t) (d : Site W ℓ → ℕ)
    (hK : (∑ i, Real.exp (-(t/4)*(d i : ℝ)))≤K)
    (h : ∀ i, (∫⁻ ω, scalarSquarePower q (f ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ)))) :
    sumRootCoordinateMoment μ q f≤ENNReal.ofReal (P*K) := by
  have hMom (i : Site W ℓ) :
      (∫⁻ ω, scalarSquarePower q (f ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-(0:ℝ)-t*(d i : ℝ))) := by
    simpa only [neg_zero,zero_sub,neg_mul] using h i
  have hS := sumRootCoordinateMoment_le_of_expEnvelope μ f q P 0 t (zero_le_one.trans hP) d hMom
  refine hS.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [neg_zero,zero_div,Real.exp_zero,mul_one]
  exact mul_le_mul (Real.rpow_le_self_of_one_le hP (by norm_num))
    ((sum_exp_decay_decreasing d (show t/4≤t/2 by linarith)).trans hK)
    (by positivity) (zero_le_one.trans hP)

theorem sumRootCoordinateMoment_sub_le_of_spatial
    (μ : Measure Ω) (f g : Ω → BandVector W ℓ) (hf : ∀ i, Measurable (fun ω ↦ f ω i))
    {q : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (P h t K : ℝ) (hP : 1≤P) (d : Site W ℓ → ℕ)
    (hK : (∑ i, Real.exp (-(t/4)*(d i : ℝ)))≤K)
    (hF : ∀ i, (∫⁻ ω, scalarSquarePower q (f ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hG : ∀ i, (∫⁻ ω, scalarSquarePower q (g ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hDiff : ∀ i, (∫⁻ ω, scalarSquarePower q (f ω i-g ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-h))) :
    sumRootCoordinateMoment μ q (fun ω i ↦ f ω i-g ω i)≤ENNReal.ofReal (2*P^2*K*Real.exp (-h/4)) := by
  have hP₀ : (0:ℝ)≤P := zero_le_one.trans hP
  have hP₂ : 1≤2*P := by linarith
  have hM (i : Site W ℓ) : (∫⁻ ω, scalarSquarePower q (f ω i-g ω i) ∂μ)≤
      ENNReal.ofReal ((2*P^2)*Real.exp (-(h/2)-(t/2)*(d i : ℝ))) := by
    have hTail := (lintegral_scalarSquarePower_sub_le_add μ _ _ (hf i) hq hq').trans (add_le_add (hF i) (hG i))
    have hTail' : (∫⁻ ω, scalarSquarePower q (f ω i-g ω i) ∂μ)≤ENNReal.ofReal ((2*P)*Real.exp (-t*(d i : ℝ))) := by
      refine hTail.trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    refine (expEnvelope_two_bounds hP hP₂ (hDiff i) hTail').trans_eq ?_
    congr 1
    rw [show (-h)/2+(-t*(d i:ℝ))/2=-(h/2)-(t/2)*(d i:ℝ) by ring]
    ring
  have h2P : 1≤2*P^2 := by nlinarith [one_le_pow₀ hP (n := 2)]
  refine (sumRootCoordinateMoment_le_of_expEnvelope μ (fun ω i ↦ f ω i-g ω i) q
    (2*P^2) (h/2) (t/2) (zero_le_one.trans h2P) d hM).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show -(h/2)/2= -h/4 by ring,show t/2/2=t/4 by ring]
  calc
    _ ≤ (2*P^2)*Real.exp (-h/4)*K :=
      mul_le_mul (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le h2P (by norm_num)) (Real.exp_nonneg _))
        hK (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

end NHBandPoisson
