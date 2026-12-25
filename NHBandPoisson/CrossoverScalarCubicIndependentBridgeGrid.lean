module

public import NHBandPoisson.CrossoverScalarCubicVariance
public import NHBandPoisson.CrossoverWickBridgeFixedBlockProduct
public import NHBandPoisson.WeakProbabilityApproximateProduct

/-! The full scalar cubic has a joint product limit with the
independent-innovation bridge at an ordered finite time grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

theorem tendsto_crossoverOmittedBlockFraction {kept gap : ℕ} (hd : 0<kept+gap)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ ((((L n/(kept+gap))*gap+L n%(kept+gap):ℕ):ℝ)/(L n:ℝ)))
      atTop (𝓝 ((gap:ℝ)/((kept+gap:ℕ):ℝ))) := by
  let d := kept+gap
  have hL' : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hI : Tendsto (fun n ↦ (L n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL'
  have hRem : Tendsto (fun n ↦ ((L n%d:ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
    have hU := hI.const_mul (d:ℝ)
    rw [mul_zero] at hU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
    change ((L n%d:ℕ):ℝ)/(L n:ℝ)≤(d:ℝ)*(L n:ℝ)⁻¹
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mod_lt _ hd).le) (Nat.cast_nonneg _)
  have hCount := ((tendsto_crossoverBlockCount_div_length hd).comp hL).const_mul (gap:ℝ)
  have h := hCount.add hRem
  rw [show (gap:ℝ)*(1/(d:ℝ))+0=(gap:ℝ)/(d:ℝ) by ring] at h
  refine h.congr fun n ↦ ?_
  push_cast
  change (gap:ℝ)*(((L n/d:ℕ):ℝ)/(L n:ℝ))+((L n%d:ℕ):ℝ)/(L n:ℝ)=_
  ring

set_option maxHeartbeats 3500000 in
theorem tendsto_crossoverScalarCubic_iidBridgeGrid_productLaw
    {r : ℕ} (t : Fin (r+1) → unitInterval) (ht : StrictMono t) (h₀ : t 0=0) (h₁ : t (Fin.last r)=1)
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → Icc (0:ℝ) (1-δ)) (q₀ : Icc (0:ℝ) (1-δ)) (hq : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let G := zeroMeanGaussianLaw (crossoverScalarCubicVariance hδ hδ₁ q₀)
    let Q := (crossoverBrownianBridgePathLaw 1).map (fun f j ↦ f (t j))
    Tendsto (fun n ↦ (crossoverGaussianBlockProbability (l n+1)).map (fun x ↦
      (crossoverScalarCubicStatistic (l n+1) (q n:ℝ) x,
        fun j ↦ ringIidGaussianPathSample (l n) x (t j)))) atTop (𝓝 (G.prod Q)) := by
  intro G Q
  let L n := l n+1
  let μ n := crossoverGaussianBlockProbability (L n)
  let ν n := crossoverGaussianBlockLaw (L n)
  let w₀ := crossoverScalarInfiniteARWeight (q₀:ℝ)
  let B := crossoverScalarCubicLagSet
  let a := crossoverScalarCubicLag
  let c := crossoverScalarCubicLagWeight w₀
  let k (m : ℕ) := (m+1)^2
  let X (n : ℕ) := crossoverScalarCubicStatistic (L n) (q n:ℝ)
  let Y (m n : ℕ) := crossoverNormalizedWickSumOn (B m) a c (crossoverRetainedWickSites (L n) (k m) m)
  let U (m n : ℕ) := crossoverNormalizedWickSumOn (L:=L n) (B m) a c Finset.univ
  let Z (n : ℕ) (x : Fin (L n) → ℝ) (j : Fin (r+1)) := ringIidGaussianPathSample (l n) x (t j)
  let Gm (m : ℕ) := zeroMeanGaussianLaw (crossoverWickBlockVarianceRate
    (kept:=k m) (gap:=m) (B m) a c).toNNReal
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hX (n : ℕ) : Measurable (X n) := (continuous_crossoverScalarCubicStatistic _ _).measurable
  have hY (m n : ℕ) : Measurable (Y m n) := measurable_crossoverNormalizedWickSum _ _ _ _
  have hZ (n : ℕ) : Measurable (Z n) := measurable_pi_iff.mpr fun j ↦
    ((continuous_eval_const (t j)).comp (continuous_ringIidGaussianPathSample (l n))).measurable
  have hMain : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 G) := by
    have h := tendstoInDistribution_crossoverScalarCubicStatistic_of_varying_bulk hδ hδ₁ q q₀ hq L hL
    have h' := h.tendsto
    simp only [Measure.map_id] at h'
    change Tendsto _ atTop (𝓝 G) at h'
    refine h'.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  have hM (m : ℕ) : Tendsto (fun n ↦ (μ n).map (fun x ↦ (Y m n x,Z n x))) atTop (𝓝 ((Gm m).prod Q)) :=
    tendsto_crossoverRetainedWick_iidBridgeGrid_productLaw (by unfold k; positivity) t ht h₀ h₁
      (B m) a c (fun _ hb j ↦ crossoverScalarCubicLag_le hb j) l hl
  let P := 12/δ^2
  have hqR : Tendsto (fun n ↦ (q n:ℝ)) atTop (𝓝 (q₀:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hq
  have hBulk : ∀ᶠ n in atTop, 0≤(q n:ℝ) ∧ (q n:ℝ)≤1-δ :=
    Eventually.of_forall fun n ↦ (q n).property
  have hweights (m : ℕ) : (∑ j ∈ Finset.range m, |w₀ j|)≤P := by
    have hw (j : ℕ) := tendsto_crossoverScalarARWeight hδ hδ₁ q₀.property.1 q₀.property.2
      (fun n ↦ (q n:ℝ)) hqR hBulk L hL j
    apply le_of_tendsto (tendsto_finsetSum _ fun j _ ↦ (hw j).abs)
    filter_upwards [hBulk,hL.eventually_ge_atTop m] with n hn hLn
    have hSum := sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2 (Nat.succ_pos (l n)) (Nat.zero_le (L n))
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at hSum
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hLn)
      (fun j _ _ ↦ abs_nonneg _)).trans hSum
  have hCweights (m : ℕ) : (∑ j ∈ B m, |c j|)≤P^3/27 := by
    change (∑ j ∈ crossoverScalarCubicLagSet m, |crossoverScalarCubicLagWeight w₀ j|)≤_
    rw [sum_abs_crossoverScalarCubicLagWeight]
    gcongr
    exact hweights m
  obtain ⟨e,he,hE⟩ := exists_crossoverScalarCubic_frozenLag_sq_error hδ hδ₁ q₀.property.1 q₀.property.2
    (fun n ↦ (q n:ℝ)) hqR hBulk L hL (fun _ _ ↦ 0)
  have hE' (m : ℕ) : ∀ᶠ n in atTop, (∫ x, (X n x-U m n x)^2 ∂ν n)≤e m := by
    simpa only [X,U,ν,B,a,c,w₀,crossoverScalarCubicStatistic,add_zero] using hE m
  let C := 18*(P^3/27)^2
  let D m := 2*e m+4*C/(m+1:ℝ)
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := (he.const_mul 2).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4*C))
    simpa only [D,mul_zero,zero_add,div_eq_mul_inv,one_mul] using h
  refine tendsto_probabilityMeasure_map_prod_of_approximate_product μ X Y Z hX hY hZ G Gm Q hMain hM D hD ?_
  intro m ε hε
  let d := k m+m
  have hd : 0<d := by unfold d k; positivity
  have hdm : (m:ℝ)/(d:ℝ)≤1/(m+1:ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by positivity : 0<(m:ℝ)+1)]
    unfold d k
    push_cast
    nlinarith
  have hFrac := (tendsto_crossoverOmittedBlockFraction hd L hL).eventually_lt_const
    (show (m:ℝ)/(d:ℝ)<2/(m+1:ℝ) from hdm.trans_lt
      (div_lt_div_of_pos_right (by norm_num) (by positivity)))
  filter_upwards [hE' m,hFrac] with n hn hf
  have hOmit : (∫ x, (U m n x-Y m n x)^2 ∂ν n)≤2*C/(m+1:ℝ) := by
    have h := integral_sq_crossoverRetainedWickSum_error_le (Nat.succ_pos (l n))
      (kept:=k m) (gap:=m) (B m) a c
    calc
      _ ≤ _ := h
      _ ≤ 18*(2/(m+1:ℝ))*(P^3/27)^2 := by
        gcongr
        exact hCweights m
      _ = _ := by unfold C; ring
  have hLX : MemLp (X n) 2 (ν n) := by
    have hEq : X n = crossoverNormalizedWickSumOn (B (L n)) a
        (crossoverScalarCubicLagWeight (crossoverScalarARWeight (q n:ℝ) (L n))) Finset.univ := by
      funext x
      simpa only [X,crossoverScalarCubicStatistic,add_zero,B,a] using
        crossoverFilteredScalarCubic_eq_normalizedWickSumOn (L n) (crossoverScalarARWeight (q n:ℝ) (L n))
          (q n:ℝ) 0 x
    rw [hEq]
    exact memLp_crossoverNormalizedWickSumOn _ _ _ _
  have hLU : MemLp (U m n) 2 (ν n) := memLp_crossoverNormalizedWickSumOn _ _ _ _
  have hLY : MemLp (Y m n) 2 (ν n) := memLp_crossoverNormalizedWickSumOn _ _ _ _
  have hI : Integrable (fun x ↦ (Y m n x-X n x)^2) (ν n) := (hLY.sub hLX).integrable_sq
  have hI₁ : Integrable (fun x ↦ (X n x-U m n x)^2) (ν n) := (hLX.sub hLU).integrable_sq
  have hI₂ : Integrable (fun x ↦ (U m n x-Y m n x)^2) (ν n) := (hLU.sub hLY).integrable_sq
  have hBound : (∫ x, (Y m n x-X n x)^2 ∂ν n)≤D m := by
    calc
      _ ≤ ∫ x, 2*(X n x-U m n x)^2+2*(U m n x-Y m n x)^2 ∂ν n := by
        refine integral_mono hI ((hI₁.const_mul _).add (hI₂.const_mul _)) fun x ↦ ?_
        nlinarith only [sq_nonneg (X n x-2*U m n x+Y m n x)]
      _ ≤ _ := by
        rw [integral_add (hI₁.const_mul _) (hI₂.const_mul _),integral_const_mul,integral_const_mul]
        exact (add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num))
          (mul_le_mul_of_nonneg_left hOmit (by norm_num))).trans_eq (by unfold D; ring)
  let S := {x : Fin (L n) → ℝ | ε<dist (Y m n x) (X n x)}
  have hSub : S⊆{x | ε^2≤(Y m n x-X n x)^2} := by
    intro x hx
    change ε<dist (Y m n x) (X n x) at hx
    rw [Real.dist_eq] at hx
    exact (le_of_lt ((sq_lt_sq₀ hε.le (abs_nonneg _)).mpr hx)).trans_eq (sq_abs _)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all (ν n) fun x ↦ sq_nonneg (Y m n x-X n x)) hI (ε^2)
  change (ν n).real S≤D m/ε^2
  refine (measureReal_mono hSub).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
  rw [mul_comm]
  exact h.trans hBound

end NHBandPoisson
