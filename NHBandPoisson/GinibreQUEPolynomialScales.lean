module

public import NHBandPoisson.GinibreFamilyEigenlineIntensityTail
public import NHBandPoisson.DelocalizedQuadraticBiasScale

/-! The logarithmic wide-band scale controls the gamma and Gaussian
Chernoff exponents uniformly in the number of blocks. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem delocalizationMassAmplitude_eq_sqrt_inv_scale (W L : ℕ) :
    delocalizationMassAmplitude W L=
      Real.sqrt ((((W:ℝ)^2/(((W*L:ℕ):ℝ)*Real.log ((W*L:ℕ):ℝ))))⁻¹) := by
  let N := ((W*L:ℕ):ℝ)
  let u := N*Real.log N
  have hu : 0≤u := by
    by_cases h : W*L=0
    · change 0≤((W*L:ℕ):ℝ)*Real.log ((W*L:ℕ):ℝ)
      rw [h,Nat.cast_zero,zero_mul]
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        unfold N
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  change Real.sqrt u/W=Real.sqrt (((W:ℝ)^2/u)⁻¹)
  rw [inv_div,Real.sqrt_div hu,Real.sqrt_sq (Nat.cast_nonneg W)]

theorem tendsto_delocalizationMassAmplitude_of_logScale (W L : ℕ→ℕ)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)^2/(((W n*L n:ℕ):ℝ)*Real.log ((W n*L n:ℕ):ℝ))) atTop atTop) :
    Tendsto (fun n ↦ delocalizationMassAmplitude (W n) (L n)) atTop (𝓝 0) := by
  simp_rw [delocalizationMassAmplitude_eq_sqrt_inv_scale]
  let S (n : ℕ) := (W n:ℝ)^2/(((W n*L n:ℕ):ℝ)*Real.log ((W n*L n:ℕ):ℝ))
  have hInv : Tendsto (fun n ↦ (S n)⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero.comp hScale
  have H : Tendsto (fun n ↦ Real.sqrt (S n)⁻¹) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hInv
  rwa [Real.sqrt_zero] at H

theorem delocalizedBlockMassTolerance_le_amp (W L : ℕ) {C : ℝ} (hC : 0≤C)
    (hSmall : delocalizationMassAmplitude W L≤1)
    (hLog : C*(delocalizationMassAmplitude W L+delocalizationMassAmplitude W L^2)≤1) :
    delocalizedBlockMassTolerance C W L≤2*(Real.exp 1-1)*C*delocalizationMassAmplitude W L := by
  let a := delocalizationMassAmplitude W L
  have ha : 0≤a := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hsq : a^2≤a := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hSmall)]
  have H := exp_sub_one_le_exp_one_mul_of_le_one (by positivity : 0≤C*(a+a^2)) hLog
  change Real.exp (C*(a+1*a^2))-1≤2*(Real.exp 1-1)*C*a
  rw [one_mul]
  refine H.trans ?_
  have hExp : 0≤Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  calc
    _ ≤ (Real.exp 1-1)*(C*(a+a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hC) hExp
    _ = _ := by ring

set_option maxHeartbeats 4600000 in
theorem exp_ginibreQUE_amp_tail_le (W L : ℕ) (hW : 0<W) (hL : 0<L) {E : ℝ} (hE : 0<E) :
    let N := ((W*L:ℕ):ℝ)
    let t := Real.sqrt (8*E)*delocalizationMassAmplitude W L
    t≤1 →
    Real.exp (-(W:ℝ)*min (t^2) t/8)≤N^(-E) ∧ Real.exp (-N*min (t^2) t/8)≤N^(-E) := by
  intro N t hT
  have hw : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hl : 1≤(L:ℝ) := by exact_mod_cast hL
  have hN : 1≤N := by unfold N; exact_mod_cast Nat.mul_pos hW hL
  have hn : 0<N := zero_lt_one.trans_le hN
  have hLog : 0≤Real.log N := Real.log_nonneg hN
  have ht : 0≤t := by
    unfold t delocalizationMassAmplitude
    positivity
  have hMin : min (t^2) t=t^2 := min_eq_left (by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hT)])
  have hSq : t^2=8*E*(N*Real.log N)/(W:ℝ)^2 := by
    unfold t delocalizationMassAmplitude
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤8*E),div_pow,Real.sq_sqrt (mul_nonneg hn.le hLog)]
    ring
  have hNorm : (W:ℝ)*t^2/8=E*(L:ℝ)*Real.log N := by
    rw [hSq]
    have hN' : N=(W:ℝ)*L := by simp only [N,Nat.cast_mul]
    rw [hN']
    field_simp
  have hnW : (W:ℝ)≤N := by
    unfold N
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_right hw.le hl
  have hReal : E*Real.log N≤(W:ℝ)*t^2/8 := by
    rw [hNorm,mul_comm E (L:ℝ),mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hE.le hLog) hl
  have Hr : Real.exp (-(W:ℝ)*min (t^2) t/8)≤N^(-E) := by
    rw [hMin,Real.rpow_def_of_pos hn]
    apply Real.exp_le_exp.mpr
    linarith only [hReal]
  refine ⟨Hr,(Real.exp_le_exp.mpr ?_).trans Hr⟩
  rw [hMin]
  have H := mul_le_mul_of_nonneg_right hnW (sq_nonneg t)
  linarith only [H]

end NHBandPoisson
