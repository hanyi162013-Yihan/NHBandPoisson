module

public import NHBandPoisson.CrossoverCenterAngularHeatBridge
public import NHBandPoisson.CrossoverCenterAngularDeterminantLimit
public import NHBandPoisson.CrossoverCyclicInverseEnergy
public import NHBandPoisson.CrossoverCompactInverseQuadratic
public import NHBandPoisson.CrossoverCompactBridgeLogEnergy

/-! On the spectral heat bridge the angular determinant with its
linear phase removed converges to the exponential of the stationary
quadratic coefficient. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 6900000 in
theorem exists_tendsto_measureReal_crossoverCenterAngularHeatDeterminant
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]), 0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u, ζ u⁻¹= -ζ u) ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u, ‖ζ u‖≤s) ∧
      ∀ e>0, Tendsto (fun n ↦ (ginibreSpectralHeatBridge k (t n) (l n)).real
        {x | let a := ginibreAngularIncrementWeight 0
             let Y := ginibreCyclicLinearFilterInverse (finRotate (l n+1)).symm a (1-a) (l n+1) (ζ ∘ x)
             e<‖crossoverCenterAngularDeterminantPhaseRemoved Y-
               Complex.exp ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖}) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hI,hQ⟩ :=
    exists_integrable_tendsto_integral_norm_crossoverCenterAngularHeatQuadratic
      k hk hδ hs hT l t ht ht₀ hTime hl
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,?_⟩
  let ν n := ginibreSpectralHeatBridge k (t n) (l n)
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let a := ginibreAngularIncrementWeight 0
  let b := 1-a
  let Y (n : ℕ) (x : Fin (l n+1)→G[k]) :=
    ginibreCyclicLinearFilterInverse (finRotate (l n+1)).symm a b (l n+1) (ζ ∘ x)
  let ρ n := 8*crossoverCompactMovingLogRadius (t n)
  let c : ℂ := ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ,mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul (8:ℝ)
  have hρ₀ (n : ℕ) : 0≤ρ n := mul_nonneg (by norm_num) (crossoverCompactMovingLogRadius_pos (ht n)).le
  have hb : 1/2≤b := (ginibreAngularIncrementWeight_contracts 0 le_rfl zero_lt_one).1
  have ha : |-a/b|≤1/2 := by
    rw [show -a/b=crossoverScalarARParameter 0 from
      (crossoverScalarARParameter_eq_compact 0 le_rfl zero_lt_one).symm]
    have h := (crossoverScalarAR_coefficients (q:=0) (δ:=1) le_rfl (by norm_num) le_rfl (by norm_num)).2.1
    norm_num at h ⊢
    exact h
  have hClip : Tendsto (fun n ↦ (ν n).real {x | ∃ i, ρ n<ginibreMatrixOperatorNorm (Y n x i)}) atTop (𝓝 0) := by
    obtain ⟨A,hA,hMom₄₀⟩ := hMom 40 (by decide)
    have h := tendsto_measureReal_crossoverCompactBridge_maxLog_of_moments
      k hT l t ht ht₀ hTime hl ζ hA.le hMom₄₀
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro x ⟨i,hi⟩
    by_contra! hx
    have hx' : ∀ i, ‖(ζ ∘ x) i‖ ≤ crossoverCompactMovingLogRadius (t n) := by
      intro j
      exact le_of_not_gt fun hj ↦ hx ⟨j,hj⟩
    have hBound := norm_ginibreCyclicLinearFilterInverse_sup_le (finRotate (l n+1)).symm a b (l n+1)
      (Nat.succ_pos _) (by norm_num : (0:ℝ)≤1/2) (by norm_num) hb ha (ζ ∘ x) hx' i
    norm_num at hBound
    exact hi.not_ge hBound
  have hEnergy (n : ℕ) (x : Fin (l n+1)→G[k]) :
      (∑ i, ginibreMatrixOperatorNorm (Y n x i)^2)≤64*∑ i, ‖ζ (x i)‖^2 := by
    have h := sum_sq_norm_ginibreCyclicLinearFilterInverse_le (finRotate (l n+1)).symm a b
      (l n+1) (Nat.succ_pos _) (by norm_num : (0:ℝ)≤1/2) (by norm_num) hb ha (ζ ∘ x)
    norm_num at h
    exact h
  have hRem (u : ℝ) (hu : 0<u) : Tendsto (fun n ↦ (ν n).real
      {x | u<ρ n*∑ i, ginibreMatrixOperatorNorm (Y n x i)^2}) atTop (𝓝 0) := by
    obtain ⟨A,hA,hMom₂⟩ := hMom 2 (by decide)
    obtain ⟨B,hB,hMoment⟩ := exists_eventually_integral_crossoverCompactBridge_logPower_le
      k hT l t ht ht₀ hTime hl ζ (by decide : 0<(2:ℕ)) hA.le hMom₂
    have hLimit := hρ.mul_const (64*B*(T+1)/u)
    simp only [zero_mul] at hLimit
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hLimit
    filter_upwards [hMoment,hTime.eventually_le_const (show T<T+1 by linarith)] with n hn hTot
    let F (x : Fin (l n+1)→G[k]) := (ρ n*64)*∑ i, ‖ζ (x i)‖^2
    have hFS : ∀ x, 0≤F x := fun x ↦ mul_nonneg (mul_nonneg (hρ₀ n) (by norm_num))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hF : Integrable F (ν n) := hn.1.const_mul _
    have hSub : {x | u<ρ n*∑ i, ginibreMatrixOperatorNorm (Y n x i)^2}⊆{x | u≤F x} := by
      intro x hx
      exact hx.le.trans ((mul_le_mul_of_nonneg_left (hEnergy n x) (hρ₀ n)).trans_eq
        (by unfold F; ring))
    have hAux := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hFS) hF u
    have hBound : (∫ x,F x ∂ν n)≤(ρ n*64)*(B*(T+1)) := by
      unfold F
      rw [integral_const_mul]
      have hE := hn.2
      rw [Real.sq_sqrt (ht n).le] at hE
      exact mul_le_mul_of_nonneg_left
        (hE.trans ((by rw [mul_assoc] : B*(l n+1:ℝ)*t n = B*((l n+1:ℝ)*t n)).trans_le
          (mul_le_mul_of_nonneg_left hTot hB))) (mul_nonneg (hρ₀ n) (by norm_num))
    calc
      _ ≤ ((ρ n*64)*(B*(T+1)))/u := by
        apply (le_div_iff₀ hu).mpr
        have h := (mul_le_mul_of_nonneg_left (measureReal_mono hSub (measure_ne_top _ _)) hu.le).trans (hAux.trans hBound)
        rwa [mul_comm] at h
      _ = _ := by ring
  have hQProb (u : ℝ) (hu : 0<u) : Tendsto (fun n ↦ (ν n).real
      {x | u<‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖}) atTop (𝓝 0) := by
    have hT := hQ.div_const u
    simp only [zero_div] at hT
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hT
    filter_upwards [hI] with n hn
    let F (x : Fin (l n+1)→G[k]) := ‖crossoverCenterAngularHeatQuadratic ζ x-c‖
    have hF : Integrable F (ν n) := (hn.sub (integrable_const c)).norm
    have hSub : {x | u<‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖}⊆{x | u≤F x} :=
      fun x hx ↦ show u ≤ F x from
        (show u < ‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖ from hx).le
    have hAux := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hF u
    apply (le_div_iff₀ hu).mpr
    have h := (mul_le_mul_of_nonneg_left (measureReal_mono hSub (measure_ne_top _ _)) hu.le).trans hAux
    rwa [mul_comm] at h
  exact tendsto_measureReal_crossoverCenterAngularDeterminantPhaseRemoved ν k hk l Y ρ
    hρ (Eventually.of_forall hρ₀) hClip hRem c hQProb

end NHBandPoisson
