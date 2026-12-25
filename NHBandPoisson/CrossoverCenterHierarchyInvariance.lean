module

public import NHBandPoisson.CrossoverCenterCriticalHierarchy
public import NHBandPoisson.CrossoverCenterFiniteTranslation

/-! Translation invariance of every locally uniform critical response limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)

def crossoverCenterFactorialDensity (k : ℕ) (C : (F[k]→ℂ)→ℝ) (ξ : F[k]→ℂ) : ℝ :=
  ‖(Matrix.vandermonde ξ).det‖^2*C ξ /
    (Real.pi^(k+1)*∏ j : F[k],(j.val.factorial:ℝ))

theorem crossoverCenterCriticalLimit_translate
    (k : ℕ) (l p : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 τ))
    (C : (F[k]→ℂ)→ℝ)
    (hLim : TendstoLocallyUniformly
      (fun n ξ ↦ crossoverCenterFiniteResponse k (l n) (p n)
        (crossoverCenterFiniteResponseOrdering k (l n) (p n)) ξ) C atTop)
    (ξ : F[k]→ℂ) (a : ℂ) : C (fun i ↦ ξ i+a)=C ξ := by
  let x := fun i ↦ ξ i+a
  let m n := ((k+1)+p n)*(l n+1)-(k+1)
  let d n := crossoverCenterFiniteResponseOrdering k (l n) (p n)
  let B := ‖diagonal x‖
  let K := ‖a‖
  let f n (z : F[k]→ℂ) := crossoverCenterFiniteResponse k (l n) (p n) (d n) z
  have hDiff : Tendsto (fun n ↦ f n x-f n ξ) atTop (𝓝 (C x-C ξ)) :=
    (hLim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)).sub
      (hLim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ ξ))
  have hZero : Tendsto (fun n ↦ f n x-f n ξ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := eventually_crossoverSpatialFiniteDividedHaarTest_abs_sub_le k hτ
      (K:=K) (B:=B) (norm_nonneg _) (norm_nonneg _) l p m hl hp hRatio
      (A:=1) ENNReal.one_ne_top (half_pos hε)
    filter_upwards [h] with n hn
    have hx := hn (d n) x (fun _ ↦ a) 1 le_rfl (fun _ ↦ le_rfl) measurable_const (fun _ ↦ le_rfl)
    have hEq := crossoverSpatialFiniteDividedHaarTest_constSource_translate k (l n) (m n) (p n) (d n) ξ a 1
    change crossoverSpatialFiniteDividedHaarTest k (l n) (m n) (p n) (d n) x (fun _ ↦ a) 1=f n ξ at hEq
    rw [hEq,abs_sub_comm] at hx
    rw [dist_zero_right,Real.norm_eq_abs]
    exact hx.trans_lt (half_lt_self hε)
  exact sub_eq_zero.mp (tendsto_nhds_unique hDiff hZero)

theorem crossoverCenterFactorialDensity_translate
    (k : ℕ) (C : (F[k]→ℂ)→ℝ)
    (hC : ∀ ξ a,C (fun i ↦ ξ i+a)=C ξ) (ξ : F[k]→ℂ) (a : ℂ) :
    crossoverCenterFactorialDensity k C (fun i ↦ ξ i+a)=crossoverCenterFactorialDensity k C ξ := by
  simp only [crossoverCenterFactorialDensity,Matrix.det_vandermonde_add,hC]

end NHBandPoisson
