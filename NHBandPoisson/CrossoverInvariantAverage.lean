module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Mean convergence for averaging operators that fix common invariant
vectors and erase individual translation differences. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_crossover_invariant_average
    {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : Filter I} (A : I→E→L[ℝ] E) (U : J→E→L[ℝ] E)
    (hA : ∀ i,‖A i‖≤1) (hU : ∀ j,‖U j‖≤1)
    (hDiff : ∀ j x,Tendsto (fun i ↦ A i (U j x-x)) F (𝓝 0))
    (hFix : ∀ y,(∀ j,U j y=y) → ∀ i,A i y=y) (x : E) :
    ∃ y : E,(∀ j,U j y=y) ∧ Tendsto (fun i ↦ A i x) F (𝓝 y) ∧
      inner ℝ x y=‖y‖^2 := by
  let K : Submodule ℝ E :=
    { carrier := {v | Tendsto (fun i ↦ A i v) F (𝓝 0)}
      zero_mem' := by simpa using (tendsto_const_nhds : Tendsto (fun _ : I ↦ (0:E)) F (𝓝 0))
      add_mem' := fun {v w} hv hw ↦ by
        change Tendsto (fun i ↦ A i (v+w)) F (𝓝 0)
        simpa only [map_add,add_zero] using hv.add hw
      smul_mem' := fun c {v} hv ↦ by
        change Tendsto (fun i ↦ A i (c • v)) F (𝓝 0)
        simpa only [map_smul,smul_zero] using hv.const_smul c }
  have hClosed : IsClosed (K : Set E) := by
    have hLipschitz (i : I) : LipschitzWith 1 (A i) :=
      (A i).lipschitzWith.weaken (by exact_mod_cast hA i)
    exact (LipschitzWith.uniformEquicontinuous (fun i v ↦ A i v) 1 hLipschitz).equicontinuous
      |>.isClosed_setOfPred_tendsto continuous_const
  let : CompleteSpace K := hClosed.completeSpace_coe
  let v := K.starProjection x
  let y := x-v
  have hv : v∈K := (K.orthogonalProjectionOnto x).property
  have hyOrth : y∈Kᗮ := K.sub_starProjection_mem_orthogonal x
  have hy (j : J) : U j y=y := by
    have hOrth := ((Submodule.mem_orthogonal K y).mp hyOrth) (U j y-y) (hDiff j y)
    have hInner : inner ℝ (U j y) y=‖y‖^2 := by
      rwa [inner_sub_left,sub_eq_zero,real_inner_self_eq_norm_sq] at hOrth
    exact eq_of_norm_le_re_inner_eq_norm_sq (𝕜:=ℝ)
      (by simpa using (U j).le_of_opNorm_le (hU j) y) (by simpa using hInner)
  refine ⟨y,hy,?_,?_⟩
  · have hZero : Tendsto (fun i ↦ A i v) F (𝓝 0) := hv
    have hSum : Tendsto (fun i ↦ A i v+A i y) F (𝓝 y) := by
      simp only [hFix y hy]
      simpa only [zero_add] using hZero.add tendsto_const_nhds
    refine hSum.congr (fun i ↦ ?_)
    rw [← map_add]
    congr 1
    dsimp [y]
    abel
  · have hOrth := ((Submodule.mem_orthogonal K y).mp hyOrth) v hv
    have hx : x=v+y := by dsimp [y]; abel
    calc
      inner ℝ x y = inner ℝ v y + inner ℝ y y := by rw [← inner_add_left,← hx]
      _ = ‖y‖^2 := by rw [hOrth,zero_add,real_inner_self_eq_norm_sq]

end NHBandPoisson
