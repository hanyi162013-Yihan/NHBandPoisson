module

public import NHBandPoisson.CrossoverChannelWickRetainedLimit
public import NHBandPoisson.CrossoverGaussianApproximationSecondMoment
public import NHBandPoisson.CrossoverRetainedWickSecondMoment

/-! A finite-range Wick kernel on a fixed finite family of innovations
has a cyclic Gaussian limit with a variance bounded in terms of its coefficients. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "μ[" L "]" => Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)

theorem crossoverChannelWickBlockVarianceRate_le {K : Type*} {kept gap : ℕ}
    (hd : 0<kept+gap) (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ)
    (ha : ∀ j ∈ B, ∀ r, a j r≤gap) :
    crossoverChannelWickBlockVarianceRate (kept:=kept) (gap:=gap) B a b c ≤ 18*(∑ b ∈ B, |c b|)^2 := by
  let d := kept+gap
  let S := crossoverRetainedWickSites d kept gap
  let V := crossoverNormalizedChannelWickSumOn B a b c S
  let f := crossoverChannelWickBlockPolynomial (kept:=kept) (gap:=gap) B a b c
  let c₀ := (Real.sqrt d)⁻¹
  let C := 18*(∑ b ∈ B, |c b|)^2
  have hEq (x : ℕ → ℝ) :
      V (crossoverFiniteChannelInnovations I d x) = c₀*f (crossoverGaussianBlock (d*Fintype.card I) x 0) := by
    unfold V crossoverNormalizedChannelWickSumOn S
    rw [crossoverRetainedChannelWickSum_eq_blocks B a b c ha]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (crossoverGaussianBlock (d*Fintype.card I) x j))]
    change c₀*(∑ j ∈ Finset.range (d/d), f (crossoverGaussianBlock (d*Fintype.card I) x j)) = _
    rw [Nat.div_self hd,Finset.sum_range_one]
  have hV := integral_sq_crossoverNormalizedChannelWickSumOn_le B a b c S
  have hV' : (∫ x, (V x)^2 ∂μ[d]) ≤ C := by
    refine hV.trans ?_
    have hCard : S.card ≤ d := by
      simpa only [Finset.card_univ,Fintype.card_fin] using (Finset.card_le_card (Finset.subset_univ S))
    have hFrac : (S.card:ℝ)/(d:ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast hCard)
    unfold C
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFrac (by norm_num)) (sq_nonneg _)).trans_eq
      (by rw [mul_one])
  have hMean : (∫ z, f z ∂crossoverGaussianBlockLaw (d*Fintype.card I))=0 := integral_crossoverWickBlockPolynomial _ _ _
  have hF : MemLp f 2 (crossoverGaussianBlockLaw (d*Fintype.card I)) := memLp_crossoverWickBlockPolynomial_two _ _ _
  have hVar : variance f (crossoverGaussianBlockLaw (d*Fintype.card I)) =
      ∫ z, (f z)^2 ∂crossoverGaussianBlockLaw (d*Fintype.card I) := by
    rw [variance_eq_sub hF,hMean,zero_pow (by decide),sub_zero]
    rfl
  have hScale : c₀^2=(d:ℝ)⁻¹ := by
    simp only [c₀,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hPush {g : (ℕ → ℝ) → Fin (d*Fintype.card I) → ℝ}
      (hg : MeasurePreserving g crossoverInfiniteInnovationLaw (crossoverGaussianBlockLaw (d*Fintype.card I)))
      (F : (Fin (d*Fintype.card I) → ℝ) → ℝ) (hF' : AEStronglyMeasurable F (crossoverGaussianBlockLaw (d*Fintype.card I))) :
      (∫ x, F x ∂crossoverGaussianBlockLaw (d*Fintype.card I)) = ∫ x, F (g x) ∂crossoverInfiniteInnovationLaw := by
    rw [← hg.map_eq] at hF' ⊢
    exact integral_map hg.aemeasurable hF'
  have hf₂ : AEStronglyMeasurable (fun x ↦ c₀^2*(f x)^2) (crossoverGaussianBlockLaw (d*Fintype.card I)) :=
    (hF.integrable_sq.const_mul _).aestronglyMeasurable
  have hVl : MemLp V 2 μ[d] := memLp_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  change variance f (crossoverGaussianBlockLaw (d*Fintype.card I))/(d:ℝ) ≤ C
  rw [hVar,div_eq_mul_inv,mul_comm,← hScale,← integral_const_mul]
  rw [hPush (measurePreserving_crossoverGaussianBlock_apply (Nat.mul_pos hd Fintype.card_pos) 0) _ hf₂]
  have hMP := measurePreserving_crossoverFiniteChannelInnovations I d
  have hφ := hVl.integrable_sq.aestronglyMeasurable
  rw [← hMP.map_eq] at hφ hV'
  rw [integral_map hMP.aemeasurable hφ] at hV'
  refine le_trans ?_ hV'
  apply le_of_eq
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by simp only [hEq,mul_pow,d]

theorem exists_gaussianLimit_and_secondMoment_crossoverFiniteRangeChannelWickSum {K : Type*} (gap : ℕ)
    (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ) (ha : ∀ j ∈ B, ∀ r, a j r≤gap) :
    ∃ σ : ℝ≥0, (σ:ℝ)≤18*(∑ b ∈ B, |c b|)^2 ∧
      TendstoInDistribution (fun (L : ℕ) (x : Fin L × I → ℝ) ↦ crossoverNormalizedChannelWickSumOn B a b c Finset.univ x)
        atTop (id : ℝ → ℝ) (fun L ↦ μ[L]) (gaussianReal 0 σ) ∧
      Tendsto (fun L : ℕ ↦ ∫ x,(crossoverNormalizedChannelWickSumOn B a b c Finset.univ x)^2 ∂μ[L])
        atTop (𝓝 (σ:ℝ)) := by
  let d (k : ℕ) := k+1+gap
  let T := (∑ b ∈ B, |c b|)^2
  let v (k : ℕ) := crossoverChannelWickBlockVarianceRate (kept:=k+1) (gap:=gap) B a b c
  let δ (k : ℕ) := 18*((gap:ℝ)+1)*T/(d k:ℝ)
  have hd (k : ℕ) : 0<d k := by unfold d; omega
  have hU (k : ℕ) : v k≤18*T := crossoverChannelWickBlockVarianceRate_le (hd k) B a b c ha
  have hNd : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show k ≤ d k from by unfold d; omega) tendsto_id
  have hdT : Tendsto (fun k ↦ (d k:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hNd
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp hdT).const_mul (18*((gap:ℝ)+1)*T)
  have hApprox (k : ℕ) : ∀ᶠ L in atTop,
      (∫ x, (crossoverNormalizedChannelWickSumOn B a b c Finset.univ x -
        crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites L (k+1) gap) x)^2
          ∂μ[L]) ≤ δ k := by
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
    refine (integral_sq_crossoverNormalizedChannelWickSum_diff_le B a b c (Finset.subset_univ _)).trans ?_
    rw [card_crossoverOmittedWickSites]
    push_cast
    change 18*((((L/d k:ℕ):ℝ)*(gap:ℝ)+((L%d k:ℕ):ℝ))/L)*T ≤ δ k
    unfold δ
    calc
      _ ≤ 18*(((gap:ℝ)+1)/(d k:ℝ))*T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
  have hv₀ (k : ℕ) : 0≤v k := by
    unfold v crossoverChannelWickBlockVarianceRate
    exact div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)
  obtain ⟨σ,hσ,hCLT,hMoment⟩ := exists_gaussianLimit_and_secondMoment_of_L2_approximations
    (fun L ↦ μ[L]) (fun _ ↦ crossoverNormalizedChannelWickSumOn B a b c Finset.univ)
    (fun k L ↦ crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites L (k+1) gap))
    (fun _ ↦ memLp_crossoverNormalizedChannelWickSumOn B a b c _)
    (fun _ _ ↦ memLp_crossoverNormalizedChannelWickSumOn B a b c _)
    (fun k ↦ (v k).toNNReal) (18*T).toNNReal (fun k ↦ Real.toNNReal_mono (hU k))
    (fun k ↦ tendstoInDistribution_crossoverRetainedChannelWickSum (hd k) B a b c ha)
    (fun k ↦ by
      rw [Real.coe_toNNReal _ (hv₀ k)]
      exact tendsto_integral_sq_crossoverRetainedChannelWickSum (hd k) B a b c ha)
    δ hδ hApprox
  have hσ' : (σ:ℝ)≤↑((18*T).toNNReal) := NNReal.coe_le_coe.mpr hσ
  rw [Real.coe_toNNReal _ (by unfold T; positivity)] at hσ'
  exact ⟨σ,hσ',hCLT,hMoment⟩

theorem exists_tendstoInDistribution_crossoverFiniteRangeChannelWickSum {K : Type*} (gap : ℕ)
    (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ) (ha : ∀ j ∈ B, ∀ r, a j r≤gap) :
    ∃ σ : ℝ≥0, (σ:ℝ)≤18*(∑ b ∈ B, |c b|)^2 ∧
      TendstoInDistribution (fun (L : ℕ) (x : Fin L × I → ℝ) ↦ crossoverNormalizedChannelWickSumOn B a b c Finset.univ x)
        atTop (id : ℝ → ℝ) (fun L ↦ μ[L]) (gaussianReal 0 σ) := by
  obtain ⟨σ,hσ,hCLT,_⟩ := exists_gaussianLimit_and_secondMoment_crossoverFiniteRangeChannelWickSum gap B a b c ha
  exact ⟨σ,hσ,hCLT⟩

end NHBandPoisson
