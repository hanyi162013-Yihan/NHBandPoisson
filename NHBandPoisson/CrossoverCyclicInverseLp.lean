module

public import NHBandPoisson.GinibreCyclicFilterLp

/-! The cyclic inverse filter and its finite-memory approximation
have uniform moment bounds under any law with bounded marginal moments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω J E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem memLp_and_eLpNorm_crossoverCyclicInverse_tail_le
    (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1≤p) (prev : J→J)
    (z : J→Ω→E) {v : ℝ} (hv : 0≤v)
    (hz : ∀ i,MemLp (z i) p μ ∧ eLpNorm (z i) p μ≤ENNReal.ofReal v)
    {a b r : ℝ} (hb : 1/2≤b) (ha : |-a/b|≤r) (hr : r<1)
    {K N : ℕ} (hN : 0<N) (hKN : K≤N) (i : J) :
    let X (x : Ω) := ginibreCyclicLinearFilterInverse prev a b N (fun j ↦ z j x) i
    let Y (x : Ω) := b⁻¹ • ginibreCyclicGeometricSum prev (-a/b) K (fun j ↦ z j x) i
    let B := 2*v/(1-r)^2
    (MemLp X p μ ∧ eLpNorm X p μ≤ENNReal.ofReal B) ∧
    (MemLp Y p μ ∧ eLpNorm Y p μ≤ENNReal.ofReal B) ∧
    (MemLp (X-Y) p μ ∧ eLpNorm (X-Y) p μ≤ENNReal.ofReal (2*B*r^K)) := by
  intro X Y B
  let d := -a/b
  let c := (b*(1-d^N))⁻¹
  let A := v/(1-r)
  let C := 2/(1-r)
  let S (m : ℕ) (x : Ω) := ginibreCyclicGeometricSum prev d m (fun j ↦ z j x) i
  have hr₀ : 0≤r := (abs_nonneg _).trans ha
  have hGap : 0<1-r := sub_pos.mpr hr
  have hb₀ : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hA : 0≤A := div_nonneg hv hGap.le
  have hC : 0≤C := by dsimp only [C]; positivity
  have hB : 0≤B := by dsimp only [B]; positivity
  have hPow (m : ℕ) : |d^m|≤r^m := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha m
  have hDen : 1-r≤1-d^N := by
    have h := (le_abs_self (d^N)).trans ((hPow N).trans
      (show r^N≤r by simpa only [pow_one] using pow_le_pow_of_le_one hr₀ hr.le hN))
    linarith
  have hc₀ : 0≤c := inv_nonneg.mpr (mul_nonneg hb₀.le (hGap.le.trans hDen))
  have hHalf : 0<(1/2:ℝ)*(1-r) := mul_pos (by norm_num) hGap
  have hReciprocal : ((1/2:ℝ)*(1-r))⁻¹=C := by
    dsimp only [C]
    rw [mul_inv_rev]
    norm_num [div_eq_mul_inv, mul_comm]
  have hc : |c|≤C := by
    rw [abs_of_nonneg hc₀]
    have h : (1/2)*(1-r)≤b*(1-d^N) := mul_le_mul hb hDen hGap.le hb₀.le
    exact ((inv_le_inv₀ (mul_pos hb₀ (hGap.trans_le hDen)) hHalf).mpr h).trans_eq hReciprocal
  have hInv : |b⁻¹|≤C := by
    rw [abs_of_nonneg (inv_nonneg.mpr hb₀.le)]
    have h : (1/2)*(1-r)≤b := by linarith
    exact ((inv_le_inv₀ hb₀ hHalf).mpr h).trans_eq hReciprocal
  have hCdiff : c-b⁻¹=c*d^N := by
    dsimp only [c]
    field_simp [hb₀.ne', (hGap.trans_le hDen).ne']; ring
  have hCd : |c-b⁻¹|≤C*r^K := by
    rw [hCdiff,abs_mul]
    exact mul_le_mul hc ((hPow N).trans (pow_le_pow_of_le_one hr₀ hr.le hKN)) (abs_nonneg _) hC
  have hSLp (m : ℕ) : MemLp (S m) p μ := by
    simp only [S,← ginibreCyclicGeometricWindow_zero]
    exact memLp_ginibreCyclicGeometricWindow z (fun j ↦ (hz j).1) prev d 0 m i
  have hS (m : ℕ) : eLpNorm (S m) p μ≤ENNReal.ofReal A := by
    simp only [S,← ginibreCyclicGeometricWindow_zero]
    refine (eLpNorm_ginibreCyclicGeometricWindow_le hp z (fun j ↦ (hz j).2) prev ha hr 0 m i).trans_eq ?_
    rw [pow_zero,one_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr hGap.le)]
    congr 1
    simp only [A,div_eq_mul_inv,mul_comm]
  have hT : eLpNorm (S N-S K) p μ≤ENNReal.ofReal (A*r^K) := by
    change eLpNorm (fun x ↦ S N x-S K x) p μ≤_
    simp only [S,ginibreCyclicGeometricSum_sub_eq_window prev d hKN]
    refine (eLpNorm_ginibreCyclicGeometricWindow_le hp z (fun j ↦ (hz j).2) prev ha hr K N i).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0≤r^K*(1-r)⁻¹)]
    congr 1
    dsimp only [A]
    ring
  have hScale {f : Ω→E} {α D F : ℝ} (hD : 0≤D)
      (hα : |α|≤D) (hf : eLpNorm f p μ≤ENNReal.ofReal F) :
      eLpNorm (α • f) p μ≤ENNReal.ofReal (D*F) := by
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_mul hD]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hα) hf
  have hBX : C*A=B := by
    dsimp only [C,A,B]
    field_simp [hGap.ne']
  have hXY : X-Y=c • (S N-S K)+(c-b⁻¹) • S K := by
    funext x
    change c • S N x-b⁻¹ • S K x=c • (S N x-S K x)+(c-b⁻¹) • S K x
    rw [smul_sub,sub_smul]
    abel
  have hXLp : MemLp X p μ := (hSLp N).const_smul c
  have hYLp : MemLp Y p μ := (hSLp K).const_smul b⁻¹
  refine ⟨⟨hXLp,?_⟩,⟨hYLp,?_⟩,⟨hXLp.sub hYLp,?_⟩⟩
  · change eLpNorm (c • S N) p μ≤_
    rw [← hBX]
    exact hScale hC hc (hS N)
  · change eLpNorm (b⁻¹ • S K) p μ≤_
    rw [← hBX]
    exact hScale hC hInv (hS K)
  · rw [hXY]
    refine (eLpNorm_add_le hp).trans ?_
    calc
      _ ≤ ENNReal.ofReal (C*(A*r^K))+ENNReal.ofReal ((C*r^K)*A) :=
        add_le_add (hScale hC hc hT) (hScale (mul_nonneg hC (pow_nonneg hr₀ _)) hCd (hS K))
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),← hBX]
        congr 1
        ring

end NHBandPoisson
