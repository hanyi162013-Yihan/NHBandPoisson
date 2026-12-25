module

public import NHBandPoisson.CrossoverCompactBridgeMarginalLp
public import NHBandPoisson.CrossoverCompactBridgeMaxLog

/-! Heat increment log moments bound the expected total energy and
control the moving chart cutoff for any chosen clipped logarithm. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem exists_eventually_integral_crossoverCompactBridge_logPower_le
    (k : ℕ) {T : ℝ} (hT : 0<T) (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (ζ : G[k]→M[k]) {p : ℕ} (hp : 0<p) {C : ℝ} (hC : 0≤C)
    (hMom : ∀ t : ℝ, 0<t → t≤1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ (p:ℝ≥0∞) η ∧ eLpNorm ζ (p:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,
      let ν := ginibreSpectralHeatBridge k (t n) (l n)
      let E (x : Fin (l n+1)→G[k]) := ∑ i,‖ζ (x i)‖^p
      Integrable E ν ∧ (∫ x,E x ∂ν)≤B*(l n+1:ℝ)*(Real.sqrt (t n))^p := by
  obtain ⟨D,hD,hMarginal⟩ :=
    exists_eventually_memLp_crossoverCompactBridge_eval_le (E:=M[k]) k hT l t ht ht₀ hTime hl (p:ℝ≥0∞)
  let A := D.toReal*C
  have hA : 0≤A := by dsimp only [A]; positivity
  refine ⟨A^p,pow_nonneg hA p,?_⟩
  filter_upwards [hMarginal,ht₀.eventually_le_const zero_lt_one] with n hn ht₁ ν E
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  obtain ⟨hLp,hNorm⟩ := hMom _ (ht n) ht₁
  have hP (i : Fin (l n+1)) : Integrable (fun x ↦ ‖ζ (x i)‖^p) ν ∧
      (∫ x,‖ζ (x i)‖^p ∂ν)≤(A*Real.sqrt (t n))^p := by
    obtain ⟨hf,hfNorm⟩ := hn ζ hLp i
    have hfN := hfNorm.trans ((mul_le_mul' le_rfl hNorm).trans_eq (show
      D*ENNReal.ofReal (C*Real.sqrt (t n))=ENNReal.ofReal (A*Real.sqrt (t n)) from by
        dsimp only [A]
        rw [mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD]))
    exact ⟨hf.integrable_norm_pow',
      integral_norm_pow_le_of_eLpNorm_le_ofReal ν hp (by positivity) hf hfN⟩
  refine ⟨integrable_finsetSum _ fun i _ ↦ (hP i).1,?_⟩
  dsimp only [E]
  rw [integral_finsetSum _ (fun i _ ↦ (hP i).1)]
  calc
    _ ≤ ∑ _i : Fin (l n+1),(A*Real.sqrt (t n))^p := Finset.sum_le_sum fun i _ ↦ (hP i).2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_add,Nat.cast_one,mul_pow]; ring

theorem tendsto_measureReal_crossoverCompactBridge_maxLog_of_moments
    (k : ℕ) {T : ℝ} (hT : 0<T) (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (ζ : G[k]→M[k]) {C : ℝ} (hC : 0≤C)
    (hMom : ∀ t : ℝ, 0<t → t≤1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 40 η ∧ eLpNorm ζ 40 η≤ENNReal.ofReal (C*Real.sqrt t)) :
    Tendsto (fun n ↦ (ginibreSpectralHeatBridge k (t n) (l n)).real
      {x | ∃ i,crossoverCompactMovingLogRadius (t n)<‖ζ (x i)‖}) atTop (𝓝 0) := by
  obtain ⟨B,hB,hBound⟩ := exists_eventually_integral_crossoverCompactBridge_logPower_le
    k hT l t ht ht₀ hTime hl ζ (show 0<(40:ℕ) by decide) hC hMom
  let ν n := ginibreSpectralHeatBridge k (t n) (l n)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let F n (x : Fin (l n+1)→G[k]) := ∑ i,‖ζ (x i)‖^40
  have hLim : Tendsto (fun n ↦ (B*(T+1))*t n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht₀.const_mul (B*(T+1))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hLim
  filter_upwards [hBound,hTime.eventually_le_const (show T<T+1 by linarith)] with n hn hTot
  have hCut : (crossoverCompactMovingLogRadius (t n))^40=(t n)^18 := by
    rw [crossoverCompactMovingLogRadius,← Real.rpow_natCast _ 40,← Real.rpow_mul (ht n).le,
      show (9/20:ℝ)*↑(40:ℕ)=↑(18:ℕ) by norm_num,Real.rpow_natCast]
  have hInc : {x : Fin (l n+1)→G[k] | ∃ i,crossoverCompactMovingLogRadius (t n)<‖ζ (x i)‖}⊆
      {x | (t n)^18≤F n x} := by
    rintro x ⟨i,hi⟩
    have h := pow_le_pow_left₀ (crossoverCompactMovingLogRadius_pos (ht n)).le hi.le 40
    rw [hCut] at h
    exact h.trans (Finset.single_le_sum (fun j _ ↦ pow_nonneg (norm_nonneg (ζ (x j))) _) (Finset.mem_univ i))
  refine (measureReal_mono hInc).trans ?_
  have hPos : 0<(t n)^18 := pow_pos (ht n) _
  apply le_of_mul_le_mul_right _ hPos
  have hF (x : Fin (l n+1)→G[k]) : 0≤F n x := Finset.sum_nonneg fun i _ ↦ by positivity
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all (ν n) hF) hn.1 ((t n)^18)
  rw [mul_comm] at h
  refine h.trans (hn.2.trans ?_)
  have hRoot : (Real.sqrt (t n))^40=(t n)^20 := by
    rw [show (40:ℕ)=2*20 by decide,pow_mul,Real.sq_sqrt (ht n).le]
  rw [hRoot]
  calc
    _ = (B*((l n+1:ℝ)*t n)*t n)*(t n)^18 := by ring
    _ ≤ _ := by gcongr; exact (ht n).le

end NHBandPoisson
