module

public import NHBandPoisson.CrossoverWickBlockingLimit
public import NHBandPoisson.CrossoverGaussianApproximationLimit

/-! The normalized cyclic sum of any finitely supported cubic Wick
polynomial converges to a centered Gaussian distribution. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory NNReal

namespace NHBandPoisson

theorem crossoverWickBlockVarianceRate_le {K : Type*} {kept gap : ℕ}
    (hd : 0<kept+gap) (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ)
    (ha : ∀ b ∈ B, ∀ r, a b r≤gap) :
    crossoverWickBlockVarianceRate (kept:=kept) (gap:=gap) B a c ≤ 18*(∑ b ∈ B, |c b|)^2 := by
  let d := kept+gap
  let S := crossoverRetainedWickSites d kept gap
  let V := crossoverNormalizedWickSumOn B a c S
  let f := crossoverWickBlockPolynomial (Finset.univ ×ˢ B)
    (fun p : Fin kept × K ↦ fun r ↦ crossoverWickBlockOffset (gap:=gap) p.1 (a p.2 r)) (fun p ↦ c p.2)
  let c₀ := (Real.sqrt d)⁻¹
  let C := 18*(∑ b ∈ B, |c b|)^2
  have hEq (x : ℕ → ℝ) :
      V (crossoverFiniteInnovations d x) = c₀*f (crossoverGaussianBlock d x 0) := by
    unfold V crossoverNormalizedWickSumOn S
    rw [crossoverRetainedWickSum_eq_blocks B a c ha]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (crossoverGaussianBlock d x j))]
    change c₀*(∑ j ∈ Finset.range (d/d), f (crossoverGaussianBlock d x j)) = _
    rw [Nat.div_self hd,Finset.sum_range_one]
  have hV := integral_sq_crossoverNormalizedWickSumOn_le hd B a c S
  have hV' : (∫ x, (V x)^2 ∂crossoverGaussianBlockLaw d) ≤ C := by
    refine hV.trans ?_
    have hCard : S.card ≤ d := by
      simpa only [Finset.card_univ,Fintype.card_fin] using (Finset.card_le_card (Finset.subset_univ S))
    have hFrac : (S.card:ℝ)/(d:ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast hCard)
    unfold C
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFrac (by norm_num)) (sq_nonneg _)).trans_eq
      (by rw [mul_one])
  have hMean : (∫ z, f z ∂crossoverGaussianBlockLaw d)=0 := integral_crossoverWickBlockPolynomial _ _ _
  have hF : MemLp f 2 (crossoverGaussianBlockLaw d) := memLp_crossoverWickBlockPolynomial_two _ _ _
  have hVar : variance f (crossoverGaussianBlockLaw d) =
      ∫ z, (f z)^2 ∂crossoverGaussianBlockLaw d := by
    rw [variance_eq_sub hF,hMean,zero_pow (by decide),sub_zero]
    rfl
  have hScale : c₀^2=(d:ℝ)⁻¹ := by
    simp only [c₀,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hPush {g : (ℕ → ℝ) → Fin d → ℝ}
      (hg : MeasurePreserving g crossoverInfiniteInnovationLaw (crossoverGaussianBlockLaw d))
      (F : (Fin d → ℝ) → ℝ) (hF' : AEStronglyMeasurable F (crossoverGaussianBlockLaw d)) :
      (∫ x, F x ∂crossoverGaussianBlockLaw d) = ∫ x, F (g x) ∂crossoverInfiniteInnovationLaw := by
    rw [← hg.map_eq] at hF' ⊢
    exact integral_map hg.aemeasurable hF'
  have hf₂ : AEStronglyMeasurable (fun x ↦ c₀^2*(f x)^2) (crossoverGaussianBlockLaw d) :=
    (hF.integrable_sq.const_mul _).aestronglyMeasurable
  have hVl : MemLp V 2 (crossoverGaussianBlockLaw d) := memLp_crossoverNormalizedWickSumOn _ _ _ _
  change variance f (crossoverGaussianBlockLaw d)/(d:ℝ) ≤ C
  rw [hVar,div_eq_mul_inv,mul_comm,← hScale,← integral_const_mul]
  rw [hPush (measurePreserving_crossoverGaussianBlock_apply hd 0) _ hf₂]
  refine le_trans ?_ hV'
  rw [hPush (measurePreserving_crossoverFiniteInnovations d) _ hVl.integrable_sq.aestronglyMeasurable]
  apply le_of_eq
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by simp only [hEq,mul_pow,d]

theorem exists_tendstoInDistribution_crossoverFiniteRangeWickSum {K : Type*} (gap : ℕ)
    (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ) (ha : ∀ b ∈ B, ∀ r, a b r≤gap) :
    ∃ σ : ℝ≥0, (σ:ℝ)≤18*(∑ b ∈ B, |c b|)^2 ∧
      TendstoInDistribution (fun (L : ℕ) (x : Fin L → ℝ) ↦ crossoverNormalizedWickSumOn B a c Finset.univ x)
        atTop (id : ℝ → ℝ) crossoverGaussianBlockLaw (gaussianReal 0 σ) := by
  let d (k : ℕ) := k+1+gap
  let T := (∑ b ∈ B, |c b|)^2
  let v (k : ℕ) := crossoverWickBlockVarianceRate (kept:=k+1) (gap:=gap) B a c
  let δ (k : ℕ) := 18*((gap:ℝ)+1)*T/(d k:ℝ)
  have hd (k : ℕ) : 0<d k := by unfold d; omega
  have hU (k : ℕ) : v k≤18*T := crossoverWickBlockVarianceRate_le (hd k) B a c ha
  have hNd : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show k ≤ d k from by unfold d; omega) tendsto_id
  have hdT : Tendsto (fun k ↦ (d k:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hNd
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp hdT).const_mul (18*((gap:ℝ)+1)*T)
  have hApprox (k : ℕ) : ∀ᶠ L in atTop,
      (∫ x, (crossoverNormalizedWickSumOn B a c Finset.univ x -
        crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites L (k+1) gap) x)^2
          ∂crossoverGaussianBlockLaw L) ≤ δ k := by
    filter_upwards [eventually_ge_atTop ((d k)^2)] with L hL
    have hL₀ : 0<L := (pow_pos (hd k) _).trans_le hL
    have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL₀
    have hd' : 0<(d k:ℝ) := Nat.cast_pos.mpr (hd k)
    have hN : ((L/d k:ℕ):ℝ)*(d k:ℝ)≤L := by exact_mod_cast Nat.div_mul_le_self L (d k)
    have hR : ((L%d k:ℕ):ℝ)*(d k:ℝ)≤L := by
      have hMod : ((L%d k:ℕ):ℝ) ≤ (d k:ℝ) := by exact_mod_cast (Nat.mod_lt L (hd k)).le
      refine (mul_le_mul_of_nonneg_right hMod hd'.le).trans ?_
      exact_mod_cast (show d k*d k≤L by simpa only [pow_two] using hL)
    have hCount : (((L/d k:ℕ):ℝ)*(gap:ℝ)+((L%d k:ℕ):ℝ))/L ≤ ((gap:ℝ)+1)/(d k:ℝ) := by
      apply (div_le_div_iff₀ hL' hd').mpr
      nlinarith [mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg gap)]
    refine (integral_sq_crossoverRetainedWickSum_error_le hL₀ B a c).trans ?_
    push_cast
    change 18*((((L/d k:ℕ):ℝ)*(gap:ℝ)+((L%d k:ℕ):ℝ))/L)*T ≤ δ k
    unfold δ
    calc
      _ ≤ 18*(((gap:ℝ)+1)/(d k:ℝ))*T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨σ,hσ,hCLT⟩ := exists_tendstoInDistribution_gaussian_of_L2_approximations
    crossoverGaussianBlockLaw (fun _ ↦ crossoverNormalizedWickSumOn B a c Finset.univ)
    (fun k L ↦ crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites L (k+1) gap))
    (fun _ ↦ memLp_crossoverNormalizedWickSumOn B a c _)
    (fun _ _ ↦ memLp_crossoverNormalizedWickSumOn B a c _)
    (fun k ↦ (v k).toNNReal) (18*T).toNNReal (fun k ↦ Real.toNNReal_mono (hU k))
    (fun k ↦ tendstoInDistribution_crossoverRetainedWickSum (hd k) B a c ha) δ hδ hApprox
  have hσ' : (σ:ℝ)≤↑((18*T).toNNReal) := NNReal.coe_le_coe.mpr hσ
  rw [Real.coe_toNNReal _ (by unfold T; positivity)] at hσ'
  exact ⟨σ,hσ',hCLT⟩

end NHBandPoisson
