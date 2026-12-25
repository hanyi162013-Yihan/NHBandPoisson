module

public import NHBandPoisson.GinibreUnitaryHeatNormalization
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.OrderClosed

/-! A small excess of the total variation at short times forces exact
unit mass in total variation at every time, by the semigroup identity. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace NHBandPoisson

def ginibreUnitarySpectralHeatL1 (k : ℕ) (t : ℝ) : ℝ :=
  ∫ u : ComplexUnitary (Fin k), ‖ginibreUnitarySpectralHeat k t u‖
    ∂complexUnitaryHaar (Fin k)

theorem one_le_ginibreUnitarySpectralHeatL1 (k : ℕ) (t : ℝ) (ht : 0<t) :
    1≤ginibreUnitarySpectralHeatL1 k t := by
  have h := norm_integral_le_integral_norm (μ:=complexUnitaryHaar (Fin k))
    (fun u ↦ ginibreUnitarySpectralHeat k t u)
  rw [integral_ginibreUnitarySpectralHeat t ht,norm_one] at h
  exact h

theorem ginibreUnitarySpectralHeatL1_add_le (k : ℕ) (s t : ℝ) (hs : 0<s) (ht : 0<t) :
    ginibreUnitarySpectralHeatL1 k (s+t) ≤
      ginibreUnitarySpectralHeatL1 k s * ginibreUnitarySpectralHeatL1 k t := by
  let U := ComplexUnitary (Fin k)
  let H := complexUnitaryHaar (Fin k)
  let p := ginibreUnitarySpectralHeat k s
  let q := ginibreUnitarySpectralHeat k t
  let f (g : U × U) := ‖p g.1‖ * ‖q (g.1⁻¹*g.2)‖
  have hf : Continuous f := (p.continuous.comp continuous_fst).norm.mul
    (q.continuous.comp ((continuous_inv.comp continuous_fst).mul continuous_snd)).norm
  have hInt : Integrable f (H.prod H) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : Integrable (fun u : U ↦ ‖ginibreUnitarySpectralHeat k (s+t) u‖) H :=
    (ginibreUnitarySpectralHeat k (s+t)).continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold ginibreUnitarySpectralHeatL1
  calc
    _ ≤ ∫ u : U, ∫ v : U, f (v,u) ∂H ∂H := by
      apply integral_mono hL hInt.integral_prod_right
      intro u
      change ‖ginibreUnitarySpectralHeat k (s+t) u‖ ≤ ∫ v : U, f (v,u) ∂H
      rw [← integral_ginibreUnitarySpectralHeat_convolution s t hs ht u]
      simpa only [norm_mul,f,p,q] using norm_integral_le_integral_norm (μ:=H)
        (fun v : U ↦ p v*q (v⁻¹*u))
    _ = ∫ g : U × U, f g ∂H.prod H := (integral_prod_symm f hInt).symm
    _ = ∫ v : U, ∫ u : U, f (v,u) ∂H ∂H := integral_prod f hInt
    _ = _ := by
      have h (v : U) : (∫ u : U, ‖q (v⁻¹*u)‖ ∂H) = ∫ u : U, ‖q u‖ ∂H :=
        integral_mul_left_eq_self (fun u : U ↦ ‖q u‖) v⁻¹
      calc
        _ = ∫ v : U, ‖p v‖ * (∫ u : U, ‖q (v⁻¹*u)‖ ∂H) ∂H := by
          apply integral_congr_ae
          filter_upwards [] with v
          exact integral_const_mul ‖p v‖ _
        _ = _ := by
          simp_rw [h]
          exact integral_mul_const _ _

theorem ginibreUnitarySpectralHeatL1_nat_mul_le (k : ℕ) (s : ℝ) (hs : 0<s)
    (n : ℕ) (hn : 0<n) :
    ginibreUnitarySpectralHeatL1 k ((n:ℝ)*s) ≤ (ginibreUnitarySpectralHeatL1 k s)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n; simp
    · have h0 : 0<n := Nat.pos_of_ne_zero hz
      have hN : 0<(n:ℝ)*s := mul_pos (by exact_mod_cast h0) hs
      rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
      exact (ginibreUnitarySpectralHeatL1_add_le k ((n:ℝ)*s) s hN hs).trans
        (mul_le_mul_of_nonneg_right (ih h0) ((one_le_ginibreUnitarySpectralHeatL1 k s hs).trans'
          zero_le_one))

theorem ginibreUnitarySpectralHeatL1_eq_one_of_small_time_bound
    (k : ℕ) (t t₀ C b : ℝ) (ht : 0<t) (ht₀ : 0<t₀) (hC : 0≤C) (hb : 0<b)
    (hsmall : ∀ s : ℝ, 0<s → s≤t₀ →
      ginibreUnitarySpectralHeatL1 k s ≤ 1+C*Real.exp (-b/s)) :
    ginibreUnitarySpectralHeatL1 k t=1 := by
  let d := b/t
  have hd : 0<d := div_pos hb ht
  let f (n : ℕ) := (n:ℝ)*(C*Real.exp (-d*(n:ℝ)))
  have hs : Summable f := by
    have he := (Real.summable_pow_mul_exp_neg_nat_mul 1 hd).mul_left C
    apply he.congr
    intro n
    simp only [f,pow_one]
    ring
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (f n)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp hs.tendsto_atTop_zero
  have hThreshold : ∀ᶠ n : ℕ in atTop, max (t/t₀) 0 < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have hbound : ∀ᶠ n : ℕ in atTop, ginibreUnitarySpectralHeatL1 k t≤Real.exp (f n) := by
    filter_upwards [hThreshold] with n hn
    have hn0 : (0:ℝ)<n := (le_max_right _ _).trans_lt hn
    have hNat : 0<n := by exact_mod_cast hn0
    let s := t/(n:ℝ)
    have hs0 : 0<s := div_pos ht hn0
    have hs1 : s≤t₀ := by
      apply (div_le_iff₀ hn0).mpr
      have h := (div_lt_iff₀ ht₀).mp ((le_max_left _ _).trans_lt hn)
      rw [mul_comm]
      exact h.le
    have hts : (n:ℝ)*s=t := by dsimp [s]; field_simp
    have hArg : -b/s=-d*(n:ℝ) := by dsimp [s,d]; field_simp
    have he := hsmall s hs0 hs1
    rw [hArg] at he
    rw [← hts]
    calc
      _ ≤ (ginibreUnitarySpectralHeatL1 k s)^n := ginibreUnitarySpectralHeatL1_nat_mul_le k s hs0 n hNat
      _ ≤ (1+C*Real.exp (-d*(n:ℝ)))^n := pow_le_pow_left₀
        ((one_le_ginibreUnitarySpectralHeatL1 k s hs0).trans' zero_le_one) he _
      _ ≤ (Real.exp (C*Real.exp (-d*(n:ℝ))))^n := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [add_comm] using Real.add_one_le_exp (C*Real.exp (-d*(n:ℝ)))
      _ = Real.exp (f n) := by rw [← Real.exp_nat_mul]
  exact le_antisymm (ge_of_tendsto hlim hbound) (one_le_ginibreUnitarySpectralHeatL1 k t ht)

end NHBandPoisson
