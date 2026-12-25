module

public import NHBandPoisson.CrossoverCompactFreeHeatCubicWindow
public import NHBandPoisson.CrossoverCompactCubicPhaseCriticalPrefixError
public import NHBandPoisson.GinibreSpectralHeatLogMoments

/-! The actual independent heat law has the same quantitative
phase comparison between the whole ring and a retained prefix. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 22000000 in
theorem exists_integral_abs_crossoverCompactFreeHeatPhasePrefix_le
    (k : ℕ) (hk : 0<k) {δ s qMax H : ℝ}
    (hδ : 0<δ) (hs : 0<s) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) (hH : 0≤H) :
    ∃ (ζ : G[k]→M[k]) (ε C r : ℝ),
      0<ε ∧ ε≤δ ∧ 0<C ∧ 0≤r ∧ r<1 ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      ∀ {t W : ℝ},0<t → t≤1 → 0≤W → W*t≤H →
        ∀ (L m N : ℕ),0<m → ∀ (hm : m<L),2*N≤m →
          ∀ q∈Icc (0:ℝ) qMax,
          let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
          let ν := Measure.pi (fun _ : Fin L ↦ η)
          let len := L-m+2*N
          let p (x : Fin L→G[k]) := crossoverCompactLinearCubicPhase q W (ζ ∘ x)
          let p₀ (x : Fin L→G[k]) := crossoverCompactLinearCubicPhase q W (ζ ∘ x ∘ Fin.castLE hm.le)
          (∫ x,|p x-p₀ x| ∂ν)≤C*((L:ℝ)*r^N+Real.sqrt (((len:ℝ)+(N:ℝ)^2)*t)) := by
  obtain ⟨γ,hγ,hRatio⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  let r := max (1/2) γ
  have hr₀ : 0≤r := (by norm_num : (0:ℝ)≤1/2).trans (le_max_left _ _)
  have hr : r<1 := max_lt (by norm_num) hγ.2
  obtain ⟨ε,ζ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hSize,hMom⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk δ s hδ hs
  obtain ⟨A,hA,hLog⟩ := hMom 6 (by decide)
  let D := (384*(k:ℝ)*(A/(1-r))^3)^2*(2*(1-r)⁻¹)
  have hD : 0≤D := by unfold D; positivity
  obtain ⟨C,hC,hError⟩ := exists_integral_abs_crossoverCompactCubicPhaseCriticalPrefix_le k
    hD hA.le hH hr₀ hr
  refine ⟨ζ,ε,C,r,hε,hε',hC,hr₀,hr,hζ,hOdd,hHerm,hExp,hZero,hSize,?_⟩
  intro t W ht ht₁ hW hWt L m N hm hmL hMN q hq η ν len p p₀
  let β := 1-ginibreAngularIncrementWeight q
  let a := -ginibreAngularIncrementWeight q/β
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero L := ⟨(hm.trans hmL).ne'⟩
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  let : IsProbabilityMeasure ν := inferInstance
  have hβ : 1/2≤β := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1
  have hAR : |a|≤r := (hRatio q hq).trans (le_max_right _ _)
  obtain ⟨hNeg,hLocal,hLocalNorm⟩ := hLog t ht ht₁
  let : TopologicalSpace.PseudoMetrizableSpace (M[k]) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k→Fin k→ℂ))
  let : SecondCountableTopology (M[k]) := inferInstanceAs (SecondCountableTopology (Fin k→Fin k→ℂ))
  let : ContinuousENorm (M[k]) := {
    toENorm := inferInstance
    continuous_enorm := by
      change Continuous (fun X : M[k] ↦ ‖X‖ₑ)
      simp_rw [← ofReal_norm]
      exact ENNReal.continuous_ofReal.comp continuous_norm }
  let z (i : Fin L) (x : Fin L→G[k]) := ζ (x i)
  have hEval (i : Fin L) : MeasurePreserving (Function.eval i) ν η :=
    measurePreserving_eval (fun _ : Fin L ↦ η) i
  have hMem (i : Fin L) : MemLp (z i) 6 ν := hLocal.comp_measurePreserving (hEval i)
  have hNorm (i : Fin L) : eLpNorm (z i) 6 ν≤ENNReal.ofReal (A*Real.sqrt t) := by
    change eLpNorm (ζ ∘ Function.eval i) 6 ν≤_
    rw [eLpNorm_comp_measurePreserving hLocal.aestronglyMeasurable (hEval i)]
    exact hLocalNorm
  let ρ := η.map ζ
  have hρ : MemLp (id : M[k]→M[k]) 6 ρ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hζ.aemeasurable).mpr hLocal
  have hρNorm : eLpNorm (id : M[k]→M[k]) 6 ρ≤ENNReal.ofReal (A*Real.sqrt t) := by
    rw [eLpNorm_map_measure continuous_id.aestronglyMeasurable hζ.aemeasurable]
    exact hLocalNorm
  let start : Fin L := ⟨m-N,by omega⟩
  let S : Finset (Fin len) := Finset.univ.filter (fun i ↦ N≤ i.val)
  have hLen : len≤L := by dsimp only [len]; omega
  have hWin := memLp_and_integral_sq_crossoverCompactFreeCubicWindow_le hLen ζ hζ hNeg
    (mul_nonneg hA.le (Real.sqrt_nonneg _)) hρ hρNorm hAR (le_max_left _ _) hr N start S
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  have hPow : (Real.sqrt t)^6=t^3 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,Real.sq_sqrt ht.le]
  have hBound : (len:ℝ)*(384*(k:ℝ)*(A*Real.sqrt t/(1-r))^3)^2*(2*(1-r)⁻¹)=D*(len:ℝ)*t^3 := by
    rw [← hPow]
    unfold D
    ring
  exact hError hmL hMN z hMem ht ht₁ hW hWt hNorm hβ hAR hWin.1 (hWin.2.trans_eq hBound)

end NHBandPoisson
