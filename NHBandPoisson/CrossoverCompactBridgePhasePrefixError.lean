module

public import NHBandPoisson.CrossoverCompactBridgeCubicWindow
public import NHBandPoisson.CrossoverCompactCubicPhaseCriticalPrefixError
public import NHBandPoisson.CrossoverCompactCubicPrefixScaleLimit

/-! On the positive-time compact bridge the phase can be computed
on a proper prefix with an error controlled by the length of the
discarded arc. The constants are uniform in the choice of prefix. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 22000000 in
theorem exists_integral_abs_crossoverCompactBridgePhasePrefix_le
    (k : ℕ) (hk : 0<k) {TMin TMax δ s qMax H : ℝ}
    (hMin : 0<TMin) (hMax : TMin≤TMax) (hδ : 0<δ) (hs : 0<s)
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) (hH : 0≤H) :
    ∃ (ζ : G[k]→M[k]) (ε C r : ℝ),
      0<ε ∧ ε≤δ ∧ 0<C ∧ 0≤r ∧ r<1 ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      ∀ {t W : ℝ},0<t → t≤1 → 0≤W → W*t≤H →
        ∀ (l m N : ℕ),0<m → ∀ (hm : m<1+l+1),2*N≤m →
          3*(1+l+1-m+2*N)≤2*(1+l+1) →
          TMin≤(l+2:ℝ)*t → (l+2:ℝ)*t≤TMax →
          ∀ q∈Icc (0:ℝ) qMax,
          let L := 1+l+1
          let len := L-m+2*N
          let ν := ginibreSpectralHeatBridge k t (1+l)
          let p (x : Fin L→G[k]) := crossoverCompactLinearCubicPhase q W (ζ ∘ x)
          let p₀ (x : Fin L→G[k]) := crossoverCompactLinearCubicPhase q W
            (ζ ∘ x ∘ Fin.castLE (show m≤L by omega))
          (∫ x,|p x-p₀ x| ∂ν)≤C*((L:ℝ)*r^N+Real.sqrt (((len:ℝ)+(N:ℝ)^2)*t)) := by
  obtain ⟨η,hη,hRatio⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  let r := max (1/2) η
  have hr₀ : 0≤r := (by norm_num : (0:ℝ)≤1/2).trans (le_max_left _ _)
  have hr : r<1 := max_lt (by norm_num) hη.2
  obtain ⟨ζ,ε,D,hε,hε',hD,hζ,hOdd,hHerm,hExp,hZero,hSize,⟨A,hA,hLog⟩,hWindow⟩ :=
    exists_crossoverCompactBridgeCubicWindow_le k hk hMin hMax hδ hs (le_max_left (1/2:ℝ) η) hr
  obtain ⟨B,hB,hStep⟩ := exists_crossoverCompactBridge_step_sixth_le k hMin hMax hA ζ hLog
  obtain ⟨C,hC,hError⟩ := exists_integral_abs_crossoverCompactCubicPhaseCriticalPrefix_le k
    hD.le hB.le hH hr₀ hr
  refine ⟨ζ,ε,C,r,hε,hε',hC,hr₀,hr,hζ,hOdd,hHerm,hExp,hZero,hSize,?_⟩
  intro t W ht ht₁ hW hWt l m N hm hmL hMN hLen ha hb q hq L len ν p p₀
  let β := 1-ginibreAngularIncrementWeight q
  let a := -ginibreAngularIncrementWeight q/β
  let : NeZero m := ⟨hm.ne'⟩
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k ht (1+l)
  have hβ : 1/2≤β := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1
  have hAR : |a|≤r := (hRatio q hq).trans (le_max_right _ _)
  let z (i : Fin L) (x : Fin L→G[k]) := ζ (x i)
  have hMem (i : Fin L) : MemLp (z i) 6 ν := (hStep ht ht₁ l ha hb i).1
  have hNorm (i : Fin L) : eLpNorm (z i) 6 ν≤ENNReal.ofReal (B*Real.sqrt t) := (hStep ht ht₁ l ha hb i).2
  let start : Fin L := ⟨m-N,by have h := hmL; dsimp only [L]; omega⟩
  let S : Finset (Fin len) := Finset.univ.filter (fun i ↦ N≤ i.val)
  have hTime : ((1+l:ℕ)+1:ℝ)*t=(l+2:ℝ)*t := by push_cast; ring
  have hWin := hWindow ht ht₁ (1+l) len hLen (hTime.symm ▸ ha) (hTime.symm ▸ hb) a hAR N start S
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  exact hError hmL hMN z hMem ht ht₁ hW hWt hNorm hβ hAR hWin.1 hWin.2

end NHBandPoisson
