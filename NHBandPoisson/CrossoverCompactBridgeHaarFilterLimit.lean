module

public import NHBandPoisson.CrossoverApproximationInProbability
public import NHBandPoisson.CrossoverCompactBridgeHaarBlockLimit
public import NHBandPoisson.CrossoverCompactBridgeStandardMoment
public import NHBandPoisson.CrossoverCyclicPolynomialTail
public import NHBandPoisson.CrossoverCyclicWeightedReadout

/-! The full cyclic inverse filter has a deterministic Haar quadratic
average given by the stationary Gaussian filter variance. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem tendsto_crossoverWeightedGeometric_squares (a b : ℝ) (ha : |a|<1) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin (N+1),(b*a^(N-j.val))^2) atTop (𝓝 (b^2/(1-a^2))) := by
  have hP : 0 < (1-|a|)*(1+|a|) := mul_pos (sub_pos.mpr ha) (by positivity)
  have ha₂ : a^2<1 := by nlinarith only [sq_abs a,hP]
  have hSeries (N : ℕ) :
      (∑ j : Fin (N+1),(b*a^(N-j.val))^2)=b^2*((1-(a^2)^(N+1))/(1-a^2)) := by
    let f (j : Fin (N+1)) := (b*a^(N-j.val))^2
    change (∑ j,f j)=_
    rw [← Equiv.sum_comp (Fin.revPerm (n:=N+1)) f,
      ← (eq_div_iff (sub_pos.mpr ha₂).ne').mpr (geom_sum_mul_neg (a^2) (N+1)),
      Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have hj : j.val≤N := by have := j.isLt; omega
    have hv : (Fin.revPerm j).val=N-j.val := by simp [Fin.val_rev]
    simp only [f,hv,Nat.sub_sub_self hj,mul_pow,pow_right_comm a j.val 2]
  have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a) ha₂).comp (tendsto_add_atTop_nat 1)
  have hOne : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := ((hOne.sub hPow).div_const (1-a^2)).const_mul (b^2)
  simpa only [hSeries,sub_zero,div_eq_mul_inv,one_mul,Function.comp_def] using h

set_option maxHeartbeats 5600000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_haarInverseScore
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (a b : ℝ) (hb : 1/2≤b) (ha : |-a/b|<1) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ D>0,∀ t : ℝ,0<t → t≤1 →
        let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (D*Real.sqrt t)) ∧
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let Z n (x : Fin (l n+1)→G[k]) := t n*∑ i,crossoverCompactStandardHaarQuadratic k
        (ginibreCyclicLinearFilterInverse (finRotate (l n+1)).symm a b (l n+1)
          (crossoverCompactStandardizedLog ζ (t n) ∘ x) i)
      let C := T*((b⁻¹)^2/(1-(-a/b)^2)*(-2*crossoverCompactHeatTimeCoefficient k))
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x-C| }) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hBlocks⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_haarBlockScore k hk hδ hs hT l t ht ht₀ hTime hl
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro ν Z C e he
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let y n := crossoverCompactStandardizedLog ζ (t n)
  let Q := crossoverCompactStandardHaarQuadratic k
  let d := -a/b
  let w (N : ℕ) (j : Fin (N+1)) := b⁻¹*d^(N-j.val)
  let c (N : ℕ) := T*((∑ j,(w N j)^2)*(-2*crossoverCompactHeatTimeCoefficient k))
  let Y (N n : ℕ) (x : Fin (l n+1)→G[k]) := t n*∑ i,Q
    (b⁻¹ • ginibreCyclicGeometricSum (finRotate (l n+1)).symm d (N+1) (y n ∘ x) i)
  have hc : Tendsto c atTop (𝓝 C) :=
    ((tendsto_crossoverWeightedGeometric_squares d b⁻¹ ha).mul_const _).const_mul T
  have hY (N : ℕ) (b₀ : ℝ) (hb₀ : 0<b₀) :
      Tendsto (fun n ↦ (ν n).real {x | b₀ < |Y N n x-c N| }) atTop (𝓝 0) := by
    refine (hBlocks N (w N) b₀ hb₀).congr' ?_
    filter_upwards [hl.eventually_ge_atTop N] with n hn
    have hLarge : N+1≤l n+1 := by omega
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, dite_eq_left hLarge]
    have hRead := sum_crossoverCyclicBlockScore_weighted_eq hLarge (y n ∘ x) d b⁻¹ Q
    change (∑ i,crossoverCyclicBlockScore hLarge
      (fun z ↦ crossoverCompactHaarWeightedScore k (w N) (y n ∘ z)) x i)=_ at hRead
    rw [hRead]
  obtain ⟨A,hA,hMom₂⟩ := hMom 2 (by decide)
  obtain ⟨B,hB,hBridge⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ 2 hA.le hMom₂
  obtain ⟨D,hD,hScore⟩ := exists_abs_crossoverCompactStandardHaarQuadratic_sub_le k
  let r := (|d|+1)/2
  have hr₀ : 0<r := by dsimp only [r]; positivity
  have hr₁ : r<1 := by dsimp only [r]; linarith
  have hRat : |d|≤r := by dsimp only [r]; linarith
  let B₀ := 2*B/(1-r)^2
  let A₀ := (T+1)*(D/2)*((2*B₀)^2+2*B₀^2)
  let E (N : ℕ) := A₀*r^(N+1)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).comp
      (tendsto_add_atTop_nat 1)).const_mul A₀
    simpa only [Function.comp_def,E,mul_zero] using h
  apply tendsto_measureReal_abs_of_meanApproximation ν Z Y c E hc hE hY _ he
  intro N
  filter_upwards [hBridge,hl.eventually_ge_atTop N,hTime.eventually_le_const (show T<T+1 by linarith)] with n hn hN hTot
  let z (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) := y n (x i)
  have hM : ∀ p ∈ ({2,((2*1:ℕ):ℝ≥0∞)}:Finset ℝ≥0∞),∀ i,
      MemLp (z i) p (ν n) ∧ eLpNorm (z i) p (ν n)≤ENNReal.ofReal B := by
    intro p hp i
    have he : p=2 := by simpa using hp
    subst p
    exact hn i
  have h := integrable_and_integral_abs_crossoverCyclicScore_tail_le
    (ν n) (finRotate (l n+1)).symm Q (continuous_crossoverCompactStandardHaarQuadratic k)
    (show 0<(1:ℕ) by decide) hD (by simpa only [pow_one] using hScore) z hB hM hb hr₀ hRat hr₁
    (Nat.succ_pos _) (show N+1≤l n+1 by omega) (t n)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [abs_of_pos (ht n),Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have hScale : t n*(l n+1:ℝ)≤T+1 := (mul_comm _ _).trans_le hTot
  change t n*(l n+1:ℝ)*(D/2)*((2*B₀)^2+2*B₀^(2*1))*r^(N+1)≤_
  norm_num only [Nat.mul_one]
  dsimp only [E,A₀]
  gcongr

end NHBandPoisson
