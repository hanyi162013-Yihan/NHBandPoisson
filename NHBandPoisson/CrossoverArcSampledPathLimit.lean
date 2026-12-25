module

public import NHBandPoisson.CrossoverArcBipartiteMovingMesh
public import NHBandPoisson.CrossoverArcBridgeCutRegularity

/-! Uniform convergence of the two path fields is enough for convergence
of the sharp spatial mesh determinant. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "PC" => C(unitInterval,ℂ)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def crossoverArcCouplingLinear : (ℂ × ℂ) →L[ℂ] M :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z ↦ crossoverArcBipartiteCoupling z.1 z.2
    map_add' := by
      intro x y
      ext i j
      fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling]
    map_smul' := by
      intro a x
      ext i j
      fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling,smul_eq_mul] }

def crossoverArcSampledPathFields (d : ℝ) (x : PC×PC) (t : ℝ) : ℂ × ℂ :=
  let u := projIcc 0 1 zero_le_one t
  (crossoverArcIntervalMark d t*x.1 u,x.2 u)

def crossoverArcSampledPathBorder (r s : ℂ) (d : ℝ) (x : PC×PC) (n : ℕ) : ℂ :=
  let a (j : ℕ) := crossoverArcSampledPathFields d x (crossoverArcMeshTime n j)
  (crossoverArcEulerCausalBorder r s ((1/(n+1):ℝ):ℂ)
    (fun j ↦ (a j).1) (fun j ↦ (a j).2) (n+1)).det

def crossoverArcPathResponse (r s : ℂ) (d : ℝ) (x : PC×PC) : ℂ :=
  crossoverArcBipartiteResponse r s
    (fun t ↦ (crossoverArcSampledPathFields d x t).1)
    (fun t ↦ (crossoverArcSampledPathFields d x t).2)

private theorem crossoverArc_coupling_norm_le (r s p q : ℂ) :
    ‖crossoverArcBipartiteCoupling (r*q) (s*p)‖≤
      ‖crossoverArcCouplingLinear‖*max (‖r‖*‖q‖) (‖s‖*‖p‖) := by
  change ‖crossoverArcCouplingLinear (r*q,s*p)‖≤_
  simpa only [Prod.norm_def,norm_mul] using crossoverArcCouplingLinear.le_opNorm (r*q,s*p)

private theorem crossoverArc_coupling_sub_norm_le (r s p q p' q' : ℂ) :
    ‖crossoverArcBipartiteCoupling (r*q) (s*p)-
      crossoverArcBipartiteCoupling (r*q') (s*p')‖≤
      ‖crossoverArcCouplingLinear‖*max (‖r‖*‖q-q'‖) (‖s‖*‖p-p'‖) := by
  change ‖crossoverArcCouplingLinear (r*q,s*p)-crossoverArcCouplingLinear (r*q',s*p')‖≤_
  rw [← map_sub]
  have h := crossoverArcCouplingLinear.le_opNorm ((r*q,s*p)-(r*q',s*p'))
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,← mul_sub,norm_mul] using h

set_option maxHeartbeats 2200000 in
theorem tendsto_crossoverArcSampledPathBorder (r s : ℂ) (hrs : r*s≠0) (d : ℝ)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    {x : ℕ→PC×PC} {x₀ : PC×PC} (hX : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ crossoverArcSampledPathBorder r s d (x n) (N n)) atTop
      (𝓝 (crossoverArcPathResponse r s d x₀)) := by
  let a (v : PC×PC) (t : ℝ) := crossoverArcSampledPathFields d v t
  let p (t : ℝ) := (a x₀ t).1
  let q (t : ℝ) := (a x₀ t).2
  let p₀ (t : ℝ) := x₀.1 (projIcc 0 1 zero_le_one t)
  have hP₀ : Continuous p₀ := x₀.1.continuous.comp continuous_projIcc
  have hQ : Continuous q := x₀.2.continuous.comp continuous_projIcc
  have hPi (t : ℝ) : IntervalIntegrable p volume 0 t :=
    intervalIntegrable_crossoverArcIntervalMark_mul d p₀ hP₀ t
  have hPm : Measurable p := (measurable_crossoverArcIntervalMark d).mul hP₀.measurable
  have hPc (t : ℝ) (ht : t∈Ioo (0:ℝ) 1 \ ({d}:Set ℝ)) : ContinuousAt p t :=
    (continuousAt_crossoverArcIntervalMark_of_pos ht.1.1 (by simpa only [mem_singleton_iff] using ht.2)
      ).mul hP₀.continuousAt
  obtain ⟨B,hB⟩ := hX.isCompact_insert_range.isBounded.exists_norm_le
  have hB₀ : 0≤B := (norm_nonneg x₀).trans (hB _ (mem_insert _ _))
  let C := ‖crossoverArcCouplingLinear‖
  let R := C*max (‖r‖*B) (‖s‖*B)
  have hR₀ : 0≤R := by dsimp only [R,C]; positivity
  have hNorm (v : PC×PC) (hv : v∈insert x₀ (range x)) (t : ℝ) :
      ‖(a v t).1‖≤B ∧ ‖(a v t).2‖≤B := by
    let u := projIcc 0 1 zero_le_one t
    have h₁ : ‖v.1 u‖≤B := (v.1.norm_coe_le_norm u).trans ((le_max_left _ _).trans (hB v hv))
    have h₂ : ‖v.2 u‖≤B := (v.2.norm_coe_le_norm u).trans ((le_max_right _ _).trans (hB v hv))
    refine ⟨?_,h₂⟩
    change ‖crossoverArcIntervalMark d t*v.1 u‖≤B
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_crossoverArcIntervalMark_le_one d t)).trans h₁
  have hRval (v : PC×PC) (hv : v∈insert x₀ (range x)) (t : ℝ) :
      ‖crossoverArcBipartiteCoupling (r*(a v t).2) (s*(a v t).1)‖≤R := by
    refine (crossoverArc_coupling_norm_le r s _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (max_le_max
      (mul_le_mul_of_nonneg_left (hNorm v hv t).2 (norm_nonneg r))
      (mul_le_mul_of_nonneg_left (hNorm v hv t).1 (norm_nonneg s))) (norm_nonneg _)
  let e (n : ℕ) := C*max (‖r‖*‖(x n).2-x₀.2‖) (‖s‖*‖(x n).1-x₀.1‖)
  have hE₀ (n : ℕ) : 0≤e n := by dsimp only [e,C]; positivity
  have hE : Tendsto e atTop (𝓝 0) := by
    have hF := (continuous_fst.tendsto x₀).comp hX
    have hG := (continuous_snd.tendsto x₀).comp hX
    have h₁ := ((hF.sub_const x₀.1).norm).const_mul ‖s‖
    have h₂ := ((hG.sub_const x₀.2).norm).const_mul ‖r‖
    simpa only [Function.comp_def,sub_self,norm_zero,mul_zero,max_self,e] using (h₂.max h₁).const_mul C
  have hError (n : ℕ) (t : ℝ) :
      ‖crossoverArcBipartiteCoupling (r*(a (x n) t).2) (s*(a (x n) t).1)-
        crossoverArcBipartiteCoefficient r s p q t‖≤e n := by
    let u := projIcc 0 1 zero_le_one t
    have h₁ : ‖(a (x n) t).1-p t‖≤‖(x n).1-x₀.1‖ := by
      change ‖crossoverArcIntervalMark d t*(x n).1 u-crossoverArcIntervalMark d t*x₀.1 u‖≤_
      rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_crossoverArcIntervalMark_le_one d t)).trans
        (((x n).1-x₀.1).norm_coe_le_norm u)
    have h₂ : ‖(a (x n) t).2-q t‖≤‖(x n).2-x₀.2‖ := ((x n).2-x₀.2).norm_coe_le_norm u
    refine (crossoverArc_coupling_sub_norm_le r s _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (max_le_max
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg r))
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg s))) (norm_nonneg _)
  exact tendsto_crossoverArcBipartiteMovingMeshBorder N hN r s hrs p q
    (fun n j ↦ (a (x n) (crossoverArcMeshTime (N n) j)).1)
    (fun n j ↦ (a (x n) (crossoverArcMeshTime (N n) j)).2)
    hPi (hQ.intervalIntegrable 0) hPm hQ.measurable (countable_singleton d) hPc
    (fun _ _ ↦ hQ.continuousAt) hR₀ (fun t _ ↦ hRval _ (mem_insert _ _) t)
    (fun n j _ ↦ hRval _ (mem_insert_of_mem _ (mem_range_self n)) (crossoverArcMeshTime (N n) j))
    e hE₀ hE (fun n j _ ↦ hError n (crossoverArcMeshTime (N n) j))

end NHBandPoisson
