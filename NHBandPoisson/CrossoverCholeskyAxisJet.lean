module

public import NHBandPoisson.CrossoverCholeskyEulerGenerator

/-! The diagonal entries of the Euler quadratic jet are the
second directional coefficients along the Cholesky coordinate flows. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]

theorem crossoverGaussianQuadraticJet_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (a : EuclideanSpace ℝ ι) (Q : Matrix ι ι ℝ) (i : ι) (t : ℝ) :
    crossoverGaussianQuadraticJet c a Q (PiLp.single 2 i t)=c+t*a i+t^2/2*Q i i := by
  have hLin : (∑ j,a j*(PiLp.single 2 i t : EuclideanSpace ℝ ι) j)=a i*t := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    · simp
  have hQuad : (∑ j,∑ l,Q j l*((PiLp.single 2 i t : EuclideanSpace ℝ ι) j*
      (PiLp.single 2 i t : EuclideanSpace ℝ ι) l))=Q i i*(t*t) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h
        simp [h]
      · simp
    · intro j _ h
      simp [h]
    · simp
  rw [crossoverGaussianQuadraticJet,hLin,hQuad]
  ring

theorem abs_crossoverCholesky_axisCurvature_sub_le {k : ℕ}
    (f : E[k]→ℝ) (a : E[k]) (Q : Matrix K[k] K[k] ℝ) (i : K[k])
    {C : ℝ} (hRem : ∀ x,|f x-crossoverGaussianQuadraticJet (f 0) a Q x|≤C*‖x‖^3)
    {t : ℝ} (ht : 0<t) :
    |(f (PiLp.single 2 i t)+f (PiLp.single 2 i (-t))-2*f 0)/t^2-Q i i|≤2*C*t := by
  let x (s : ℝ) := (PiLp.single 2 i s : E[k])
  let e (s : ℝ) := f (x s)-crossoverGaussianQuadraticJet (f 0) a Q (x s)
  have hE (s : ℝ) : |e s|≤C*|s|^3 := by
    simpa only [e,x,PiLp.norm_single,Real.norm_eq_abs] using hRem (x s)
  have hN : 0<t^2 := pow_pos ht 2
  have hf : (f (x t)+f (x (-t))-2*f 0)/t^2-Q i i=(e t+e (-t))/t^2 := by
    unfold e x
    rw [crossoverGaussianQuadraticJet_single,crossoverGaussianQuadraticJet_single]
    field_simp
    ring
  change |(f (x t)+f (x (-t))-2*f 0)/t^2-Q i i|≤_
  rw [hf,abs_div,abs_of_pos hN,div_le_iff₀ hN]
  refine (abs_add_le _ _).trans ?_
  have h₁ := hE t
  have h₂ := hE (-t)
  rw [abs_of_pos ht] at h₁
  rw [abs_neg,abs_of_pos ht] at h₂
  calc
    _ ≤ C*t^3+C*t^3 := add_le_add h₁ h₂
    _ = _ := by ring

theorem tendsto_crossoverCholesky_axisCurvature {k : ℕ}
    (f : E[k]→ℝ) (a : E[k]) (Q : Matrix K[k] K[k] ℝ) (i : K[k])
    {C : ℝ} (hRem : ∀ x,|f x-crossoverGaussianQuadraticJet (f 0) a Q x|≤C*‖x‖^3) :
    Tendsto (fun t : ℝ ↦
      (f (PiLp.single 2 i t)+f (PiLp.single 2 i (-t))-2*f 0)/t^2) (𝓝[>] (0:ℝ)) (𝓝 (Q i i)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ ↦ (2*C)*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (a:=2*C) ht
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.dist_eq]
  exact abs_crossoverCholesky_axisCurvature_sub_le f a Q i hRem ht

theorem abs_crossoverCholesky_axisSlope_sub_le {k : ℕ}
    (f : E[k]→ℝ) (a : E[k]) (Q : Matrix K[k] K[k] ℝ) (i : K[k])
    {C : ℝ} (hRem : ∀ x,|f x-crossoverGaussianQuadraticJet (f 0) a Q x|≤C*‖x‖^3)
    {t : ℝ} (ht : 0<t) :
    |(f (PiLp.single 2 i t)-f (PiLp.single 2 i (-t)))/(2*t)-a i|≤C*t^2 := by
  let x (s : ℝ) := (PiLp.single 2 i s : E[k])
  let e (s : ℝ) := f (x s)-crossoverGaussianQuadraticJet (f 0) a Q (x s)
  have hE (s : ℝ) : |e s|≤C*|s|^3 := by
    simpa only [e,x,PiLp.norm_single,Real.norm_eq_abs] using hRem (x s)
  have hN : 0<2*t := by positivity
  have hf : (f (x t)-f (x (-t)))/(2*t)-a i=(e t-e (-t))/(2*t) := by
    unfold e x
    rw [crossoverGaussianQuadraticJet_single,crossoverGaussianQuadraticJet_single]
    field_simp
    ring
  change |(f (x t)-f (x (-t)))/(2*t)-a i|≤_
  rw [hf,abs_div,abs_of_pos hN,div_le_iff₀ hN]
  refine (abs_sub _ _).trans ?_
  have h₁ := hE t
  have h₂ := hE (-t)
  rw [abs_of_pos ht] at h₁
  rw [abs_neg,abs_of_pos ht] at h₂
  calc
    _ ≤ C*t^3+C*t^3 := add_le_add h₁ h₂
    _ = _ := by ring

theorem tendsto_crossoverCholesky_axisSlope {k : ℕ}
    (f : E[k]→ℝ) (a : E[k]) (Q : Matrix K[k] K[k] ℝ) (i : K[k])
    {C : ℝ} (hRem : ∀ x,|f x-crossoverGaussianQuadraticJet (f 0) a Q x|≤C*‖x‖^3) :
    Tendsto (fun t : ℝ ↦
      (f (PiLp.single 2 i t)-f (PiLp.single 2 i (-t)))/(2*t)) (𝓝[>] (0:ℝ)) (𝓝 (a i)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ ↦ C*t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0),mul_zero] using tendsto_const_nhds.mul (a:=C) (ht.pow 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.dist_eq]
  exact abs_crossoverCholesky_axisSlope_sub_le f a Q i hRem ht

theorem tendsto_crossoverCholesky_generator_axisReadout {k : ℕ}
    (f : E[k]→ℝ) (a : E[k]) (Q : Matrix K[k] K[k] ℝ)
    {C : ℝ} (hRem : ∀ x,|f x-crossoverGaussianQuadraticJet (f 0) a Q x|≤C*‖x‖^3) :
    Tendsto (fun t : ℝ ↦ (1/2:ℝ)*(∑ i,
      ((f (PiLp.single 2 i t)+f (PiLp.single 2 i (-t))-2*f 0)/t^2+
        crossoverCholeskyFlowDivergence k i*((f (PiLp.single 2 i t)-f (PiLp.single 2 i (-t)))/(2*t)))))
      (𝓝[>] (0:ℝ)) (𝓝 (crossoverCholeskyEulerGenerator k a Q)) := by
  have h (i : K[k]) :=
    (tendsto_crossoverCholesky_axisCurvature f a Q i hRem).add
      (tendsto_const_nhds.mul (a:=crossoverCholeskyFlowDivergence k i)
        (tendsto_crossoverCholesky_axisSlope f a Q i hRem))
  exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ h i)

end NHBandPoisson
