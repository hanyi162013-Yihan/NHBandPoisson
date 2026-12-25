module

public import NHBandPoisson.CrossoverArcTriangleFubini
public import NHBandPoisson.CrossoverArcSimplexCoefficient
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrating a function of the sum of nonnegative gaps gives the
one-dimensional Dirichlet density for that sum. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def crossoverArcGapSumIntegral : ℕ → (ℝ→ℝ) → ℝ → ℝ → ℝ
  | 0, f, x, _ => f x
  | n+1, f, x, d => ∫ t in (0:ℝ)..d, crossoverArcGapSumIntegral n f (x+t) (d-t)

theorem crossoverArcGapSumIntegral_succ (n : ℕ) (f : ℝ→ℝ) (hf : Continuous f)
    (x : ℝ) {d : ℝ} (hd : 0≤d) :
    crossoverArcGapSumIntegral (n+1) f x d =
      ∫ t in (0:ℝ)..d, (t^n/(n.factorial:ℝ))*f (x+t) := by
  induction n generalizing x d with
  | zero =>
    simp [crossoverArcGapSumIntegral]
  | succ n ih =>
    change (∫ t in (0:ℝ)..d, crossoverArcGapSumIntegral (n+1) f (x+t) (d-t)) = _
    have hInner (t : ℝ) (ht : t∈uIcc (0:ℝ) d) :
        crossoverArcGapSumIntegral (n+1) f (x+t) (d-t) =
          ∫ u in t..d, ((u-t)^n/(n.factorial:ℝ))*f (x+u) := by
      rw [uIcc_of_le hd] at ht
      rw [ih (x+t) (sub_nonneg.mpr ht.2)]
      let g (u : ℝ) := ((u-t)^n/(n.factorial:ℝ))*f (x+u)
      have h (s : ℝ) : (s^n/(n.factorial:ℝ))*f (x+t+s)=g (t+s) := by
        unfold g
        rw [show t+s-t=s by ring,add_assoc]
      simp_rw [h]
      rw [intervalIntegral.integral_comp_add_left,add_zero,show t+(d-t)=d by ring]
    rw [intervalIntegral.integral_congr hInner]
    let F (p : ℝ×ℝ) := ((p.2-p.1)^n/(n.factorial:ℝ))*f (x+p.2)
    have hF : Continuous F :=
      (((continuous_snd.sub continuous_fst).pow n).div_const _).mul
        (hf.comp (continuous_const.add continuous_snd))
    change (∫ t in (0:ℝ)..d, ∫ u in t..d, F (t,u)) = _
    rw [crossoverArc_integral_upper_triangle_swap F hF hd]
    apply intervalIntegral.integral_congr
    intro u _
    have hPower : (∫ t in (0:ℝ)..u, (u-t)^n)=u^(n+1)/((n:ℝ)+1) := by
      calc
        _ = ∫ y in (0:ℝ)..u, y^n := by
          simpa only [sub_self,sub_zero] using
            (intervalIntegral.integral_comp_sub_left (f:=fun y : ℝ ↦ y^n) (a:=0) (b:=u) u)
        _ = _ := by rw [integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero]
    unfold F
    simp only [div_eq_mul_inv,intervalIntegral.integral_mul_const]
    rw [hPower,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hFact : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn : (n:ℝ)+1≠0 := by positivity
    field_simp

end NHBandPoisson
