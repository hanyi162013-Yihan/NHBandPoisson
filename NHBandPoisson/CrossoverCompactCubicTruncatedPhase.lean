module

public import NHBandPoisson.CrossoverCompactCubicCyclicCoefficient

/-! The exact scaled phase is close in square mean to the cyclic
cubic truncated at a deterministic lag and scaled by the limiting
inverse-filter coefficient. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {k L : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactTruncatedCubicPhase (q W : ℝ) (N : ℕ) (z : Fin L→M) : ℝ :=
  let b := 1-ginibreAngularIncrementWeight q
  let a := -ginibreAngularIncrementWeight q/b
  (W*((b⁻¹)^3/54))*∑ i,ginibreCyclicAngularCubic a N z i

set_option maxHeartbeats 17000000 in
theorem memLp_and_eLpNorm_crossoverCompactCubicTruncatedPhase_error_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hL : 0<L)
    (z : Fin L→Ω→M) (hz : ∀ i,MemLp (z i) 6 μ)
    {W q v r : ℝ} (hW : 0≤W) (hv : 0≤v) (hNorm : ∀ i,eLpNorm (z i) 6 μ≤ENNReal.ofReal v)
    {N : ℕ} (hN : N≤L) :
    let b := 1-ginibreAngularIncrementWeight q
    let a := -ginibreAngularIncrementWeight q/b
    let B := 192*(k:ℝ)*(v/(1-r))^3
    let K := (3*(2/(1-r))^3+(b⁻¹)^3)/54
    let F (x : Ω) := crossoverCompactLinearCubicPhase q W (fun j ↦ z j x)-
      crossoverCompactTruncatedCubicPhase q W N (fun j ↦ z j x)
    1/2≤b → |a|≤r → r<1 →
    MemLp F 2 μ ∧ eLpNorm F 2 μ≤ENNReal.ofReal (W*(L:ℝ)*B*K*r^N) := by
  intro b a B K F hb ha hr
  let d₀ := (b⁻¹)^3/54
  let d := ((b*(1-a^L))⁻¹)^3/54
  let D := 3*(2/(1-r))^3/54
  let U (x : Ω) := ∑ j : Fin L,ginibreCyclicAngularCubic a L (fun i ↦ z i x) j
  let V (x : Ω) := ∑ j : Fin L,ginibreCyclicAngularCubic a N (fun i ↦ z i x) j
  have hEq : F = (W*(d-d₀)) • U+(W*d₀) • (U-V) := by
    funext x
    have h := crossoverCompactLinearCubicPhase_eq_cyclicAngularSum q W (fun i ↦ z i x)
    change crossoverCompactLinearCubicPhase q W (fun i ↦ z i x)=W*d*U x at h
    change crossoverCompactLinearCubicPhase q W (fun i ↦ z i x)-(W*d₀)*V x=
      (W*(d-d₀))*U x+(W*d₀)*(U x-V x)
    rw [h]
    ring
  have hB : 0≤B := by unfold B; positivity
  have hD : 0≤D := by unfold D; positivity
  have hb₀ : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hd₀ : 0≤d₀ := by unfold d₀; positivity
  have hr₀ : 0≤r := (abs_nonneg _).trans ha
  have hU : MemLp U 2 μ ∧ eLpNorm U 2 μ≤ENNReal.ofReal ((L:ℝ)*B) := by
    simpa only [Finset.card_univ,Fintype.card_fin,U,B] using
      eLpNorm_ginibreCyclicAngularCubic_finset_le z hz hv hNorm ha hr L Finset.univ
  have hV : MemLp (U-V) 2 μ ∧ eLpNorm (U-V) 2 μ≤ENNReal.ofReal ((L:ℝ)*(B*r^N)) := by
    change MemLp (fun x ↦ U x-V x) 2 μ ∧
      eLpNorm (fun x ↦ U x-V x) 2 μ≤ENNReal.ofReal ((L:ℝ)*(B*r^N))
    simpa only [U,V,B,mul_assoc] using
      eLpNorm_ginibreCyclicAngularCubic_tail_le z hz hv hNorm ha hr hN
  have hDiff : |d-d₀|≤D*r^N :=
    (abs_crossoverCompactCubicCyclicCoefficient_sub_le ha hr hb hL).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr.le hN) hD)
  have hL₁ : eLpNorm ((W*(d-d₀)) • U) 2 μ≤ENNReal.ofReal (W*(D*r^N)*((L:ℝ)*B)) := by
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,abs_mul,abs_of_nonneg hW]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hDiff hW)) hU.2).trans_eq ?_
    exact (ENNReal.ofReal_mul (mul_nonneg hW (mul_nonneg hD (pow_nonneg hr₀ _)))).symm
  have hL₂ : eLpNorm ((W*d₀) • (U-V)) 2 μ≤ENNReal.ofReal (W*d₀*((L:ℝ)*(B*r^N))) := by
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (mul_nonneg hW hd₀)]
    exact (mul_le_mul_right hV.2 _).trans_eq (ENNReal.ofReal_mul (mul_nonneg hW hd₀)).symm
  rw [hEq]
  refine ⟨(hU.1.const_smul _).add (hV.1.const_smul _),?_⟩
  refine ((eLpNorm_add_le (by norm_num : (1:ℝ≥0∞)≤2)).trans (add_le_add hL₁ hL₂)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold K D d₀
  ring

end NHBandPoisson
