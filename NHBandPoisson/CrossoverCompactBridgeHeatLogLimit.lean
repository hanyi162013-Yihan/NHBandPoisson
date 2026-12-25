module

public import NHBandPoisson.CrossoverCompactBridgeHeatQuadraticLimit
public import NHBandPoisson.CrossoverCompactBridgeAdditiveBounds
public import NHBandPoisson.CrossoverCompactBridgeExit

/-! The sum of the local heat-step log ratios on the actual compact
bridge converges in probability to its curvature correction. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

private theorem exp_neg_half_div_le (t : ℝ) (ht : 0<t) :
    Real.exp (-1/(2*t))≤8*t^2 := by
  have hp : 0<(1/(2*t):ℝ) := by positivity
  have he := Real.pow_div_factorial_le_exp (1/(2*t)) hp.le 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,mul_one] at he
  have h := one_div_le_one_div_of_le (show 0<(1/(2*t))^2/2 by positivity) he
  rw [neg_div,Real.exp_neg,← one_div]
  refine h.trans_eq ?_
  field_simp
  ring

set_option maxHeartbeats 7000000 in
theorem exists_tendsto_measureReal_crossoverCompactBridgeHeatLogRatio
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+2:ℝ)*t n) atTop (𝓝 T)) :
    let L n := 1+l n+1
    let μ n := ginibreSpectralHeatBridge k (t n) (1+l n)
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),
      0<ε ∧ ε≤δ ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      ∀ a>0,Tendsto (fun n ↦ (μ n).real {x : Fin (L n)→G[k] |
        a < |(∑ i,ginibreAngularHeatLogRatio k (t n) (ζ (x i)) (x i))-
          2*T*crossoverCompactHeatTimeCoefficient k|}) atTop (𝓝 0) := by
  intro L μ
  obtain ⟨t₀,ε₀,A,B,ht₀',hε₀,hA,hB,hCorr⟩ := exists_sum_ginibreAngularHeatLogRatio_correction k
  let s₀ := min s (Real.sqrt ε₀/(2*((k:ℝ)+1)))
  have hs₀ : 0<s₀ := lt_min hs (div_pos (Real.sqrt_pos.2 hε₀) (by positivity))
  let b n := 1+l n
  have hb : ∀ᶠ n in atTop,1≤b n := Eventually.of_forall fun n ↦ Nat.le_add_right _ _
  have hTime' : Tendsto (fun n ↦ (b n+1:ℝ)*t n) atTop (𝓝 T) := by
    refine hTime.congr fun n ↦ ?_
    dsimp only [b]
    push_cast
    ring
  obtain ⟨ε,ζ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hSize,⟨C,hC,hFourth⟩,hQuad⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridgeHeatQuadratic k hk hδ hs₀ hT b hb t ht ht₀ hTime'
  refine ⟨ε,ζ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,fun u ↦ (hSize u).trans (min_le_left _ _),?_⟩
  have hRadius (u : G[k]) : ginibreHilbertSchmidtSq (ζ u)<ε₀ := by
    have hs' : ‖ζ u‖≤Real.sqrt ε₀/(2*((k:ℝ)+1)) := (hSize u).trans (min_le_right _ _)
    have h₁ : (k:ℝ)*‖ζ u‖≤Real.sqrt ε₀/2 := by
      have h := (le_div_iff₀ (show 0<2*((k:ℝ)+1) by positivity)).mp hs'
      nlinarith only [h,norm_nonneg (ζ u)]
    refine (ginibreHilbertSchmidtSq_le_opNorm_sq (ζ u)).trans_lt ?_
    have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) h₁ 2
    rw [mul_pow,div_pow,Real.sq_sqrt hε₀.le] at h
    linarith only [h,hε₀]
  let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ (ht n)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let f (u : G[k]) := (ginibreHilbertSchmidtSq (ζ u))^2
  have hf : Measurable f := (measurable_ginibreHilbertSchmidtSq.comp hζ).pow_const 2
  have hNonneg (u : G[k]) : 0≤f u := sq_nonneg _
  let D := (k:ℝ)^4*C^4
  have hD : 0≤D := by unfold D; positivity
  have hLocal : ∀ᶠ n in atTop,Integrable f (η n) ∧ (∫ u,f u ∂η n)≤D*(t n)^2 := by
    filter_upwards [ht₀.eventually_lt_const zero_lt_one] with n hn
    obtain ⟨hLp,hLpNorm⟩ := hFourth (t n) (ht n) hn.le
    have hI : Integrable (fun u ↦ ‖ζ u‖^4) (η n) :=
      (show MemLp ζ ((4:ℕ):ℝ≥0∞) (η n) from hLp).integrable_norm_pow'
    have hN (u : G[k]) : f u≤(k:ℝ)^4*‖ζ u‖^4 := by
      have h := pow_le_pow_left₀ (ginibreHilbertSchmidtSq_nonneg' (ζ u))
        (ginibreHilbertSchmidtSq_le_opNorm_sq (ζ u)) 2
      exact h.trans_eq (by ring)
    have hID : Integrable (fun u ↦ (k:ℝ)^4*‖ζ u‖^4) (η n) := hI.const_mul _
    have hIf : Integrable f (η n) := hID.mono' hf.aestronglyMeasurable
      (ae_of_all _ fun u ↦ (Real.norm_of_nonneg (hNonneg u)).symm ▸ hN u)
    refine ⟨hIf,(integral_mono hIf hID hN).trans ?_⟩
    rw [integral_const_mul]
    have hPow : (Real.sqrt (t n))^4=(t n)^2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (ht n).le]
    have hU := integral_norm_pow_le_of_eLpNorm_le_ofReal (η n) (by decide : 0<(4:ℕ))
      (mul_nonneg hC.le (Real.sqrt_nonneg _)) hLp hLpNorm
    simpa only [mul_pow,hPow,mul_assoc,D] using
      mul_le_mul_of_nonneg_left hU (pow_nonneg (Nat.cast_nonneg k) 4)
  obtain ⟨hInt,hSum⟩ := tendsto_integral_crossoverCompactBridge_sum_nonneg_zero k l t ht ht₀ hT hTime
    (fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ hNonneg) hD hLocal
  let F n (x : Fin (L n)→G[k]) := ∑ i,f (x i)
  have hF (n : ℕ) (x : Fin (L n)→G[k]) : 0≤F n x := Finset.sum_nonneg fun i _ ↦ hNonneg _
  let p n := (l n+2:ℝ)*t n
  let K := crossoverCompactHeatTimeCoefficient k
  let R n (x : Fin (L n)→G[k]) := 8*A*p n*t n+B*F n x
  have hR (n : ℕ) (x : Fin (L n)→G[k]) : 0≤R n x :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (ht n).le))
      (ht n).le) (mul_nonneg hB.le (hF n x))
  have hRT : Tendsto (fun n ↦ ∫ x,R n x ∂μ n) atTop (𝓝 0) := by
    have hConst : Tendsto (fun n ↦ 8*A*p n*t n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((hTime.const_mul (8*A)).mul ht₀)
    have h := hConst.add (hSum.const_mul B)
    simp only [mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [hInt] with n hn
    change 8*A*p n*t n+B*(∫ x,F n x ∂μ n)=∫ x,R n x ∂μ n
    unfold R
    rw [integral_add (integrable_const _) (hn.const_mul B),integral_const,probReal_univ,one_smul,
      integral_const_mul]
  have hMax : T<2*T := by linarith only [hT]
  have hCrit : ∀ᶠ n in atTop,0<t n ∧ 1≤b n ∧ T/2≤(b n+1:ℝ)*t n ∧ (b n+1:ℝ)*t n≤2*T := by
    filter_upwards [hb,hTime'.eventually (Ioi_mem_nhds (half_lt_self hT)),hTime'.eventually_lt_const hMax]
      with n hn h₀ h₁
    exact ⟨ht n,hn,h₀.le,h₁.le⟩
  have hExit := tendsto_crossoverCompactBridge_exit_zero k (half_pos hT)
    ((half_lt_self hT).le.trans hMax.le) hε b t ht₀ hCrit
  let Bad n : Set (Fin (L n)→G[k]) := {x | ∃ i,ε≤ginibreAngularStepEnergy (x i)}
  have hExitR : Tendsto (fun n ↦ (μ n).real (Bad n)) atTop (𝓝 0) := by
    simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hExit
  intro a ha
  let Q n (x : Fin (L n)→G[k]) := ∑ i,crossoverCompactHeatQuadratic (ζ (x i))
  let d := a/3
  have hd : 0<d := by dsimp only [d]; positivity
  have hRMark : Tendsto (fun n ↦ (μ n).real {x | d<R n x}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
      simpa only [zero_div] using hRT.div_const d)
    filter_upwards [hInt] with n hn
    have hI : Integrable (R n) (μ n) := (integrable_const _).add (hn.const_mul B)
    apply (le_div_iff₀ hd).mpr
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hR n)) hI d
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx ↦ (show d<R n x from hx).le)
      (measure_ne_top _ _)) hd.le).trans hM
  have hDet := Metric.tendsto_nhds.mp (hTime.mul_const K) d hd
  let S n (x : Fin (L n)→G[k]) := ∑ i,ginibreAngularHeatLogRatio k (t n) (ζ (x i)) (x i)
  have hLim := (hExitR.add (hQuad d hd)).add hRMark
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hLim
  filter_upwards [hDet,ht₀.eventually_lt_const ht₀'] with n hn htSmall
  have hSub : {x : Fin (L n)→G[k] | a < |S n x-2*T*K|} ⊆
      (Bad n ∪ {x | d < |Q n x-T*K|}) ∪ {x | d<R n x} := by
    intro x hx
    change a < |S n x-2*T*K| at hx
    by_contra hBad
    have h₀ : ∀ i,ginibreAngularStepEnergy (x i)<ε := by
      intro i
      by_contra! hi
      exact hBad (Or.inl (Or.inl ⟨i,hi⟩))
    have hQ : |Q n x-T*K|≤d := le_of_not_gt (fun h ↦ hBad (Or.inl (Or.inr h)))
    have hr : R n x≤d := le_of_not_gt (fun h ↦ hBad (Or.inr h))
    have hE := (hCorr (t n) (ht n) htSmall.le (L n) (ζ ∘ x) x
      (fun i ↦ ⟨hHerm _,hRadius _,((hExp _ (h₀ i)).2).symm⟩)).2
    have hN : ((L n:ℕ):ℝ)*t n=p n := by dsimp only [L,p]; push_cast; ring
    have hR₀ : A*(L n:ℝ)*Real.exp (-1/(2*t n))+B*F n x≤R n x := by
      change A*(L n:ℝ)*Real.exp (-1/(2*t n))+B*F n x≤8*A*p n*t n+B*F n x
      refine add_le_add ?_ le_rfl
      calc
        _ ≤ A*(L n:ℝ)*(8*(t n)^2) :=
          mul_le_mul_of_nonneg_left (exp_neg_half_div_le _ (ht n)) (by positivity)
        _ = 8*A*((L n:ℝ)*t n)*t n := by ring
        _ = _ := by rw [hN]
    have hErr : |S n x-(p n*K+Q n x)|≤R n x := by
      rw [← hN]
      exact hE.trans hR₀
    have hm : |p n*K-T*K|<d := by simpa only [Real.dist_eq] using hn
    have he : S n x-2*T*K=(S n x-(p n*K+Q n x))+(p n*K-T*K)+(Q n x-T*K) := by ring
    rw [he] at hx
    have hTri := abs_add_le ((S n x-(p n*K+Q n x))+(p n*K-T*K)) (Q n x-T*K)
    have hTri' := abs_add_le (S n x-(p n*K+Q n x)) (p n*K-T*K)
    dsimp only [d] at hQ hr hm
    linarith only [hx,hTri,hTri',hQ,hr,hm,hErr]
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)

end NHBandPoisson
