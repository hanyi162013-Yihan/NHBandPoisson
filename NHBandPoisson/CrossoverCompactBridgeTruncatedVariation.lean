module

public import NHBandPoisson.CrossoverCompactBridgeGaussianBlockLimit
public import NHBandPoisson.CrossoverCompactCausalVariationMoments
public import NHBandPoisson.CrossoverCompactCyclicVariationWindow

/-! At fixed filter memory the compact bridge's quartic variation
vanishes at critical scaling, by Gaussian transpose symmetry. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => (Fin k×Fin k→ℝ)

theorem exists_tendsto_measureReal_crossoverCompactBridge_truncatedVariation
    (k : ℕ) (hk : 0<k) {δ s T A : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t w : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun n ↦ (l n+1:ℝ)*w n) atTop (𝓝 A))
    (hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(w n)^2) atTop (𝓝 0)) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (a b : ℝ) (N : ℕ),0<N → ∀ (F : ℂ→L[ℝ]ℝ),
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let y n := crossoverCompactStandardizedLog ζ (t n)
      let Z n (x : Fin (l n+1)→G[k]) :=
        w n*∑ i,F (crossoverCompactTruncatedCyclicVariation a b N (y n ∘ x) i)
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x| }) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hBlocks⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_gaussianBlockScore
      k hk hδ hs hT l t w ht ht₀ hTime hl hScale hSmall
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro a b N hN F ν y Z e he
  let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
  let Q := Measure.pi (fun _ : Fin (2*N+1) ↦ γ)
  let W := crossoverCompactCausalVariation (k:=k) a b N
  let W₁ := F ∘ W
  obtain ⟨D,hD,hGrowth⟩ := exists_norm_crossoverCompactCausalVariation_le hk a b N
  have hGrowth' (x : Fin (2*N+1)→V[k]) : ‖W₁ x‖≤(‖F‖*D)*∑ i,‖x i‖^4 :=
    (F.le_opNorm (W x)).trans ((mul_le_mul_of_nonneg_left (hGrowth x) (norm_nonneg _)).trans_eq (by ring))
  have hW := continuous_crossoverCompactCausalVariation (k:=k) a b N
  have hMean : (∫ x,W₁ x ∂Q)=0 := by
    have hI : Integrable W Q := integrable_crossoverCompactCausalVariation_gaussian hk a b N
    have hInt : (∫ x,W x ∂Q)=0 := integral_crossoverCompactCausalVariation_gaussian_eq_zero a b N
    change (∫ x,F (W x) ∂Q)=0
    rw [F.integral_comp_comm hI,hInt,map_zero]
  have h := hBlocks (2*N) 4 (by decide) (‖F‖*D) (by positivity) W₁ (F.continuous.comp hW)
    hGrowth' e he
  change Tendsto (fun n ↦ (ν n).real {x | e < |(if h : 2*N+1≤l n+1 then
      w n*(∑ i,crossoverCyclicBlockScore h (fun z ↦ W₁ (y n ∘ z)) x i) else 0)-
      A*(∫ z,W₁ z ∂Q)| }) atTop (𝓝 0) at h
  rw [hMean,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually_ge_atTop (2*N)] with n hn
  have hL : 2*N+1≤l n+1 := by omega
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,dite_eq_left hL,sub_zero]
  have hEq := congrArg F (sum_crossoverCompactTruncatedCyclicVariation_eq_window a b hN hL (y n ∘ x))
  simp only [map_sum] at hEq
  have hSum : (∑ i,crossoverCyclicBlockScore hL (fun z ↦ W₁ (y n ∘ z)) x i)=
      ∑ i,F (crossoverCompactTruncatedCyclicVariation a b N (y n ∘ x) i) := hEq.symm
  rw [hSum]

end NHBandPoisson
