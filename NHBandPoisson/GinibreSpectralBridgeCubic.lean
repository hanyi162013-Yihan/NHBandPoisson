module

public import NHBandPoisson.GinibreSpectralHeatLogMoments
public import NHBandPoisson.GinibreSpectralBridgeExit
public import NHBandPoisson.GinibreBridgeAngularFull

/-! The odd clipped logarithm and the actual heat kernel give the
order L times tau cubed variance for the cyclic filtered cubic. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 1400000 in
theorem exists_ginibreSpectralHeatBridge_cubic_le
    (k : ℕ) (hk : 0<k) (δ s r : ℝ) (hδ : 0<δ) (hs : 0<s) (hr₀ : 1/2≤r) (hr : r<1) :
    ∃ (T ε B : ℝ) (ζ : G[k] → M[k]), 0<T ∧ 0<ε ∧ ε≤δ ∧ 0<B ∧
      Measurable ζ ∧ (∀ u, ζ u⁻¹=-ζ u) ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε →
        ζ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u, ‖ζ u‖≤s) ∧
      (∀ j : ℕ, 0<j → ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → t≤1 →
        let η := (H[k]).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (τ : ℝ), 0<τ → ∀ (L : ℕ) [NeZero L], 2≤L → (L:ℝ)*τ≤T →
        ∀ (a : ℝ), |a|≤r → ∀ hCast : (L-1)+1=L,
      let ν := ginibreSpectralHeatBridge k τ (L-1)
      let F (x : Fin ((L-1)+1) → G[k]) :=
        ∑ i : Fin L, ginibreCyclicAngularCubic a L (ζ ∘ x ∘ Fin.cast hCast.symm) i
      MemLp F 2 ν ∧ (∫ x, (F x)^2 ∂ν) ≤ B*(L:ℝ)*τ^3 := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hCut,hMoments⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk δ s hδ hs
  obtain ⟨A,hA,hLog⟩ := hMoments 6 (by omega)
  have hJ (j : ℕ) (hj : 0<j) : ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → t≤1 →
      let η := (H[k]).withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t) := by
    obtain ⟨C,hC,h⟩ := hMoments j hj
    exact ⟨C,hC,fun t ht ht₁ ↦ (h t ht ht₁).2⟩
  obtain ⟨T,c,C,hT,hc,hC,hPeak⟩ := exists_ginibreUnitarySpectralHeatPeak_short_time k
  let q := (k:ℝ)^2/2
  let D := (C/c)*3^q
  let B := (256*D*(1-r)⁻¹+32*((1-r)⁻¹)^2+8)*(192*(k:ℝ)*(max 1 D*A/(1-r))^3)^2
  have hkr : 0<(k:ℝ) := by exact_mod_cast hk
  have hR : 0<1-r := sub_pos.mpr hr
  have hB : 0<B := by unfold B D; positivity
  refine ⟨min T 1,ε,B,ζ,lt_min hT zero_lt_one,hε,hεδ,hB,hζ,hOdd,hHerm,hExp,hZero,hCut,hJ,?_⟩
  intro τ hτ L inst hL hSmall a ha hCast ν F
  let η := (H[k]).withDensity (ginibreSpectralHeatKernel k τ)
  let ρ := η.map ζ
  let v := A*Real.sqrt τ
  let w := max 1 D*v
  have hv : 0≤v := by unfold v; positivity
  have hD : 0≤D := by unfold D; positivity
  have hw : 0≤w := by unfold w; positivity
  have hvw : v≤w := le_mul_of_one_le_left hv (le_max_left _ _)
  have hτ₁ : τ≤1 := by
    have hL₁ : (1:ℝ)≤(L:ℝ) := by exact_mod_cast (show 1≤L by omega)
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hL₁ hτ.le).trans (hSmall.trans (min_le_right T 1))
  obtain ⟨hNeg,hLp,hLpNorm⟩ := hLog τ hτ hτ₁
  have hMem : MemLp ζ 6 η := by simpa using hLp
  have hNorm : eLpNorm ζ 6 η≤ENNReal.ofReal v := by simpa using hLpNorm
  let : TopologicalSpace.PseudoMetrizableSpace (M[k]) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin k → ℂ))
  let : SecondCountableTopology (M[k]) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
  let : ContinuousENorm (M[k]) := {
    toENorm := inferInstance
    continuous_enorm := by
      change Continuous (fun X : M[k] ↦ ‖X‖ₑ)
      simp_rw [← ofReal_norm]
      exact ENNReal.continuous_ofReal.comp continuous_norm }
  have hρMem : MemLp (id : M[k] → M[k]) 6 ρ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hζ.aemeasurable).mpr hMem
  have hρNorm : eLpNorm (id : M[k] → M[k]) 6 ρ≤ENNReal.ofReal w := by
    rw [eLpNorm_map_measure continuous_id.aestronglyMeasurable hζ.aemeasurable]
    exact hNorm.trans (ENNReal.ofReal_le_ofReal hvw)
  have hUpper (j : ℕ) (hj : 0<j) (hjL : j≤L) :
      (ginibreSpectralHeatKernel k ((j:ℝ)*τ) 1).toReal ≤ C/(((j:ℝ)*τ)^q) := by
    have hJ : 0<(j:ℝ) := by exact_mod_cast hj
    have hJτ : 0<(j:ℝ)*τ := mul_pos hJ hτ
    rw [ginibreSpectralHeatKernel_one_toReal k _ hJτ]
    exact (hPeak _ hJτ ((mul_le_mul_of_nonneg_right (by exact_mod_cast hjL) hτ.le).trans
      (hSmall.trans (min_le_left T 1)))).2
  have htL : 0<(L:ℝ)*τ := by
    have hL₀ : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
    positivity
  have hLower : c/(((L:ℝ)*τ)^q) ≤ (ginibreSpectralHeatKernel k ((L:ℝ)*τ) 1).toReal := by
    rw [ginibreSpectralHeatKernel_one_toReal k _ htL]
    exact (hPeak _ htL (hSmall.trans (min_le_left T 1))).1
  have hProb := isProbabilityMeasure_ginibreSpectralHeatStep k τ hτ
  have hq : 0≤q := by unfold q; positivity
  have hMeas := measurable_ginibreSpectralHeatKernel k
  have hSG := ginibreKernelConvolutionSemigroup_spectralHeat k
  have hFinite (s : ℝ) (_ : 0<s) (u : G[k]) := ginibreSpectralHeatKernel_ne_top k s u
  have hLogs := ginibreNormalizedBridge_log_sixth_bounds k L hL (ginibreSpectralHeatKernel k)
    hMeas hSG ginibreSpectralHeatKernel_inv hFinite hτ hq hc hC.le hUpper hLower ζ hv hProb hMem hNorm hCast
  have h := memLp_and_integral_sq_ginibreBridgeAngularFull_le k L (by omega) (ginibreSpectralHeatKernel k)
    hMeas hSG ginibreSpectralHeatKernel_inv hFinite hτ hq hc hC.le hUpper hLower ζ hζ hProb
    hw ha hr₀ hr hNeg hρMem hρNorm hCast (fun i ↦ (hLogs i).1) (fun i ↦ (hLogs i).2)
  refine ⟨h.1,h.2.trans_eq ?_⟩
  have hS : (Real.sqrt τ)^6=τ^3 := by
    rw [show (Real.sqrt τ)^6=((Real.sqrt τ)^2)^3 by ring,Real.sq_sqrt hτ.le]
  unfold B w v
  calc
    _ = ((256*D*(1-r)⁻¹+32*((1-r)⁻¹)^2+8)*(192*(k:ℝ)*(max 1 D*A/(1-r))^3)^2)*
        (L:ℝ)*(Real.sqrt τ)^6 := by ring
    _ = _ := by rw [hS]

end NHBandPoisson
