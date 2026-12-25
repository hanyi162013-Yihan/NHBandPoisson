module

public import NHBandPoisson.CrossoverCompactBridgeFrobeniusLag
public import NHBandPoisson.CrossoverCompactBridgeStandardMoment
public import NHBandPoisson.CrossoverProbabilityMeanConvergence
public import NHBandPoisson.CrossoverCompactHeatQuadraticMoment
import Mathlib.Algebra.Order.Chebyshev

/-! Uniform fourth moments control all empirical Frobenius lags, so
each fixed-lag convergence on the compact heat bridge holds in mean. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

local notation "V[" k "]" => (Fin k × Fin k → ℝ)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem norm_crossoverCompactFrobeniusLagSum_le {k L : ℕ} [NeZero L]
    (d : Fin L) (z : Fin L → V[k]) :
    ‖crossoverCompactFrobeniusLagSum d z‖ ≤ (k:ℝ)^2*∑ i, ‖z i‖^2 := by
  unfold crossoverCompactFrobeniusLagSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin L, (k:ℝ)^2*((‖z i‖^2+‖z (i+d)‖^2)/2) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_crossoverCompactFrobeniusDot_le _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖z i‖-‖z (i+d)‖)]) (sq_nonneg _)
    _ = _ := by
      have hShift : (∑ i : Fin L, ‖z (i+d)‖^2) = ∑ i, ‖z i‖^2 :=
        Equiv.sum_comp (Equiv.addRight d) (fun i ↦ ‖z i‖^2)
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hShift]
      ring

set_option maxHeartbeats 3800000 in
theorem integral_sq_crossoverCompactScaledFrobeniusLagSum_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k L : ℕ} [NeZero L] (d : Fin L) (z : Ω → Fin L → V[k]) (hz : ∀ i, Measurable (fun x ↦ z x i))
    (a B : ℝ) (ha : 0≤a)
    (hMom : ∀ i, Integrable (fun x ↦ ‖z x i‖^4) μ ∧ (∫ x, ‖z x i‖^4 ∂μ)≤B) :
    let Q x := a*crossoverCompactFrobeniusLagSum d (z x)
    Integrable Q μ ∧ Integrable (fun x ↦ (Q x)^2) μ ∧
      (∫ x, (Q x)^2 ∂μ)≤(a*(L:ℝ)*(k:ℝ)^2)^2*B := by
  intro Q
  let R (x : Ω) := (a*(k:ℝ)^2)^2*(L:ℝ)*(∑ i : Fin L, ‖z x i‖^4)
  have hR : Integrable R μ :=
    (integrable_finsetSum _ fun i _ ↦ (hMom i).1).const_mul _
  have hMeas : Measurable Q := by
    unfold Q crossoverCompactFrobeniusLagSum crossoverCompactFrobeniusDot
    fun_prop
  have hPt (x : Ω) : (Q x)^2 ≤ R x := by
    have h₁ : ‖Q x‖ ≤ a*(k:ℝ)^2*(∑ i, ‖z x i‖^2) := by
      unfold Q
      rw [norm_mul, Real.norm_of_nonneg ha, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_crossoverCompactFrobeniusLagSum_le d _) ha
    have h₂ := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : Fin L ↦ ‖z x i‖^2)
    simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul] at h₂
    norm_num at h₂
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans (by
      unfold R
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  have hSq : Integrable (fun x ↦ (Q x)^2) μ :=
    hR.mono' (hMeas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPt x)
  refine ⟨((memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).2 hSq).integrable (by norm_num),hSq,?_⟩
  refine (integral_mono hSq hR hPt).trans ?_
  unfold R
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hMom i).1)]
  calc
    _ ≤ ((a*(k:ℝ)^2)^2*(L:ℝ))*∑ _ : Fin L, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hMom i).2) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

set_option maxHeartbeats 7200000 in
theorem exists_tendsto_integral_abs_crossoverCompactBridge_frobeniusLag
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]) (B : ℝ), 0<ε ∧ ε≤δ ∧ Measurable ζ ∧ 0≤B ∧
      (∀ u, ζ u⁻¹= -ζ u) ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u, ‖ζ u‖≤s) ∧
      (∀ j : ℕ, 0<j → ∃ C>0, ∀ t : ℝ, 0<t → t≤1 →
        let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let X (n : ℕ) (d : Fin (l n+1)) (x : Fin (l n+1) → G[k]) :=
        t n*crossoverCompactFrobeniusLagSum d (crossoverCompactStandardizedLog ζ (t n) ∘ x)
      (∀ᶠ n in atTop, ∀ d, Integrable (X n d) (ν n) ∧ (∫ x, ‖X n d x‖ ∂ν n)≤B) ∧
      ∀ d : ℤ, Tendsto (fun n ↦ ∫ x, |X n (Int.cast d) x-(if d=0 then T*(k:ℝ)^2 else 0)| ∂ν n)
        atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hProb⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_frobeniusLag k hk hδ hs hT l t ht ht₀ hTime hl
  obtain ⟨C,hC,hMom₄⟩ := hMom 4 (by decide)
  obtain ⟨D,hD,hBridge⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ 4 hC.le hMom₄
  let B₀ := ((T+1)*(k:ℝ)^2)^2*D^4
  refine ⟨ε,ζ,1+B₀,hε,hεδ,hζ,by unfold B₀; positivity,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro ν X
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let z (n : ℕ) (x : Fin (l n+1)→G[k]) (i : Fin (l n+1)) := crossoverCompactStandardizedLog ζ (t n) (x i)
  have hz (n : ℕ) (i : Fin (l n+1)) : Measurable (fun x ↦ z n x i) :=
    (measurable_crossoverCompactStandardizedLog ζ hζ _).comp (measurable_pi_apply i)
  have hMeas (n : ℕ) (d : Fin (l n+1)) : Measurable (X n d) := by
    change Measurable (fun x ↦ t n*crossoverCompactFrobeniusLagSum d (z n x))
    unfold crossoverCompactFrobeniusLagSum crossoverCompactFrobeniusDot
    fun_prop
  have hSq : ∀ᶠ n in atTop, ∀ d, Integrable (X n d) (ν n) ∧
      Integrable (fun x ↦ (X n d x)^2) (ν n) ∧ (∫ x, (X n d x)^2 ∂ν n)≤B₀ := by
    filter_upwards [hBridge, hTime.eventually_le_const (show T<T+1 by linarith)] with n hn hTotal d
    have hMom' (i : Fin (l n+1)) : Integrable (fun x ↦ ‖z n x i‖^4) (ν n) ∧
        (∫ x, ‖z n x i‖^4 ∂ν n)≤D^4 := by
      have h := hn i
      exact ⟨h.1.integrable_norm_pow', integral_norm_pow_le_of_eLpNorm_le_ofReal (ν n)
        (by decide : 0<(4:ℕ)) hD h.1 h.2⟩
    obtain ⟨hInt,hIntSq,hBound⟩ := integral_sq_crossoverCompactScaledFrobeniusLagSum_le
      (ν n) d (z n) (hz n) (t n) (D^4) (ht n).le hMom'
    refine ⟨hInt,hIntSq,hBound.trans ?_⟩
    unfold B₀
    rw [mul_comm (t n) ((l n+1:ℕ):ℝ), Nat.cast_add, Nat.cast_one]
    have htn := (ht n).le
    gcongr
  refine ⟨?_,?_⟩
  · filter_upwards [hSq] with n hn d
    refine ⟨(hn d).1,?_⟩
    have hDom (x : Fin (l n+1)→G[k]) : ‖X n d x‖≤1+(X n d x)^2 := by
      rw [Real.norm_eq_abs, ← sq_abs]
      nlinarith only [sq_nonneg (|X n d x|-1)]
    calc
      _ ≤ ∫ x, 1+(X n d x)^2 ∂ν n :=
        integral_mono (hn d).1.norm ((integrable_const _).add (hn d).2.1) hDom
      _ ≤ _ := by rw [integral_add (integrable_const _) (hn d).2.1, integral_const, probReal_univ, one_smul];
                  exact add_le_add le_rfl (hn d).2.2
  · intro j
    let c : ℝ := if j=0 then T*(k:ℝ)^2 else 0
    have hMom' : ∀ᶠ n in atTop, Integrable (fun x ↦ ‖X n (Int.cast j) x-c‖^2) (ν n) ∧
        (∫ x, ‖X n (Int.cast j) x-c‖^2 ∂ν n)≤2*B₀+2*c^2 := by
      filter_upwards [hSq] with n hn
      let Y := X n (Int.cast j)
      let U (x : Fin (l n+1)→G[k]) := 2*(Y x)^2+2*c^2
      have hU : Integrable U (ν n) := ((hn _).2.1.const_mul _).add (integrable_const _)
      have hPt (x : Fin (l n+1)→G[k]) : ‖Y x-c‖^2≤U x := by
        rw [Real.norm_eq_abs, sq_abs]
        unfold U
        nlinarith only [sq_nonneg (Y x+c)]
      have hI : Integrable (fun x ↦ ‖Y x-c‖^2) (ν n) :=
        hU.mono' (((hMeas n _).sub_const c).norm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt x)
      refine ⟨hI,(integral_mono hI hU hPt).trans ?_⟩
      unfold U
      rw [integral_add ((hn _).2.1.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hn _).2.2 (by norm_num)) le_rfl
    simpa only [Real.norm_eq_abs, c] using tendsto_integral_norm_sub_const_of_probability_of_sq ν
      (fun n ↦ X n (Int.cast j)) c (fun n ↦ hMeas n _)
      (fun e he ↦ by simpa only [Real.norm_eq_abs] using hProb j e he)
      (by unfold B₀; positivity) hMom'

end NHBandPoisson
