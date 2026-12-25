module

public import NHBandPoisson.CrossoverCyclicComplexShearFreezing

/-! The freezing bound holds on any measurable good event, with the
probability of its complement added to the Gaussian approximation error. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "," n "]" => EuclideanSpace ℝ (J[n]×U[k])

set_option maxHeartbeats 8500000 in
theorem exists_crossoverCyclicComplexShear_freezing_tail (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ C>0,∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ {n : ℕ} {q W : ℝ},0≤q → q≤1-δ → 0<W →
      ∀ (b c : Ω→J[n]→M[k]),Measurable b → Measurable c →
      ∀ (S : Set Ω),MeasurableSet S → ∀ {ε r : ℝ},0<ε → 0<r →
      (∀ x∈S,∀ i a j,‖b x i a j-c x i a j‖≤ε) →
      let ν := multivariateGaussian (0:E[k,n]) (crossoverCyclicProperComplexDriverCovariance k n q W)
      let T (w : Ω→J[n]→M[k]) (x : Ω×E[k,n]) :=
        crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (w x.1 i)ᴴ) x.2
      (μ.prod ν).real {x | r<dist (T b x) (T c x)} ≤
        μ.real Sᶜ+C*(ε*Real.sqrt ((n+1:ℝ)/W))^4/r^4 := by
  obtain ⟨C,hC,H⟩ := exists_crossoverCyclicComplexShear_freezing_fourth k hδ
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ n q W hq hBulk hW b c hb hc S hS ε r hε hr hApprox ν T
  classical
  let c' := S.piecewise c b
  have hc' : Measurable c' := hc.piecewise hS hb
  have hApp' : ∀ᵐ x ∂μ,∀ i a j,‖b x i a j-c' x i a j‖≤ε := by
    apply ae_of_all
    intro x i a j
    by_cases hx : x∈S
    · rw [show c' x=c x by simp [c',hx]]
      exact hApprox x hx i a j
    · rw [show c' x=b x by simp [c',hx],sub_self,norm_zero]
      exact hε.le
  let F (x : Ω×E[k,n]) := dist (T b x) (T c' x)^4
  have hI : Integrable F (μ.prod ν) ∧
      (∫ x,F x ∂μ.prod ν)≤C*(ε*Real.sqrt ((n+1:ℝ)/W))^4 := by
    simpa only [F,T,dist_eq_norm] using H μ hq hBulk hW b c' hb hc' hε hApp'
  let B : Set (Ω×E[k,n]) := {x | r<dist (T b x) (T c x)}
  let B' : Set (Ω×E[k,n]) := {x | r<dist (T b x) (T c' x)}
  let Bad : Set (Ω×E[k,n]) := Sᶜ ×ˢ univ
  have hSubset : B⊆Bad∪B' := by
    intro x hx
    by_cases hx' : x.1∈S
    · right
      have hEq : T c' x=T c x := by
        unfold T
        rw [show c' x.1=c x.1 by simp [c',hx']]
      change r<dist (T b x) (T c' x)
      rwa [hEq]
    · exact Or.inl ⟨hx',mem_univ _⟩
  have hBad : (μ.prod ν).real Bad=μ.real Sᶜ := by
    unfold Bad
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  have hB' : (μ.prod ν).real B'≤C*(ε*Real.sqrt ((n+1:ℝ)/W))^4/r^4 := by
    apply (le_div_iff₀ (pow_pos hr _)).2
    rw [mul_comm]
    have hMk := mul_meas_ge_le_integral_of_nonneg
      (μ:=μ.prod ν) (ae_of_all _ fun x ↦ pow_nonneg (dist_nonneg (x:=T b x) (y:=T c' x)) _) hI.1 (r^4)
    have hSub : B'⊆{x | r^4≤F x} := fun x hx ↦ pow_le_pow_left₀ hr.le (le_of_lt hx) _
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (pow_nonneg hr.le _)).trans (hMk.trans hI.2)
  exact (measureReal_mono hSubset).trans ((measureReal_union_le _ _).trans (add_le_add (le_of_eq hBad) hB'))

end NHBandPoisson
