module

public import NHBandPoisson.CrossoverArcSampledPathLimit
public import NHBandPoisson.CrossoverArcVaryingWeakTests

/-! Bounded continuous observables of the ideal determinant pass
to the limit along weakly converging path laws. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "PC" => C(unitInterval,ℂ)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem continuous_crossoverArcSampledPathBorder (r s : ℂ) (d : ℝ) (n : ℕ) :
    Continuous (fun x : PC×PC ↦ crossoverArcSampledPathBorder r s d x n) := by
  let t := crossoverArcMeshTime n
  let a (x : PC×PC) (j : ℕ) := crossoverArcSampledPathFields d x (t j)
  let E (j : ℕ) (x : PC×PC) : M := Matrix.diagonal ![(a x j).1,(a x j).2]
  let δ : ℂ := ((1/(n+1):ℝ):ℂ)
  let Y (k : ℕ) (x : PC×PC) :=
    crossoverArcEulerTransfer r s δ (fun j ↦ (a x j).1) (fun j ↦ (a x j).2) k
  have hE (j : ℕ) : Continuous (E j) := by
    let u := projIcc 0 1 zero_le_one (t j)
    have h₁ : Continuous (fun x : PC×PC ↦ (a x j).1) :=
      ((continuous_eval_const u).comp continuous_fst).const_mul _
    have h₂ : Continuous (fun x : PC×PC ↦ (a x j).2) :=
      (continuous_eval_const u).comp continuous_snd
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hY (k : ℕ) : Continuous (Y k) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      change Continuous (fun x ↦ (1+δ • (crossoverArcBipartiteCoupling r s*E k x))*Y k x)
      exact (continuous_const.add (((hE k).const_mul _).const_smul δ)).mul ih
  have hR : Continuous (fun x : PC×PC ↦ δ • ∑ j ∈ Finset.range (n+1),E j x*Y j x) :=
    (continuous_finsetSum (Finset.range (n+1)) fun j _ ↦ (hE j).mul (hY j)).const_smul δ
  unfold crossoverArcSampledPathBorder
  simp_rw [det_crossoverArcEulerCausalBorder]
  exact hR.matrix_det

theorem continuous_crossoverArcPathResponse (r s : ℂ) (hrs : r*s≠0) (d : ℝ) :
    Continuous (crossoverArcPathResponse r s d) :=
  continuous_crossoverArc_limit_of_moving_paths
    (F:=fun n x ↦ crossoverArcSampledPathBorder r s d x n)
    (fun a _ _ ha hx ↦ tendsto_crossoverArcSampledPathBorder r s hrs d a ha hx)

theorem tendsto_integral_crossoverArcSampledPathBorder_test (r s : ℂ) (hrs : r*s≠0) (d : ℝ)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) {μ : ℕ→ProbabilityMeasure (PC×PC)}
    {μ₀ : ProbabilityMeasure (PC×PC)} (hμ : Tendsto μ atTop (𝓝 μ₀)) (ψ : ℂ→ᵇℂ) :
    Tendsto (fun n ↦ ∫ x,ψ (crossoverArcSampledPathBorder r s d x (N n)) ∂(μ n : Measure (PC×PC)))
      atTop (𝓝 (∫ x,ψ (crossoverArcPathResponse r s d x) ∂(μ₀ : Measure (PC×PC)))) := by
  let g := ψ.compContinuous ⟨crossoverArcPathResponse r s d,continuous_crossoverArcPathResponse r s hrs d⟩
  let F (n : ℕ) (x : PC×PC) := ψ (crossoverArcSampledPathBorder r s d x (N n))
  refine tendsto_integral_crossoverArc_varyingWeakTests hμ g F
    (fun n ↦ (ψ.continuous.comp (continuous_crossoverArcSampledPathBorder r s d (N n))).measurable)
    (norm_nonneg ψ) (fun n x ↦ ψ.norm_coe_le_norm _) ?_
  intro K hK ε hε
  apply eventually_crossoverArc_uniformOn_compact_of_moving_paths g.continuous _ hK hε
  intro a x x₀ ha hx
  exact (ψ.continuous.tendsto _).comp
    (tendsto_crossoverArcSampledPathBorder r s hrs d (N ∘ a) (hN.comp ha) hx)

end NHBandPoisson
