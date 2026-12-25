module

public import NHBandPoisson.GinibreBridgeAngularCubicWindow
public import NHBandPoisson.GinibreSpectralHeatLogMoments
public import NHBandPoisson.GinibreSpectralBridgeExit
public import NHBandPoisson.CrossoverCompactBridgeStepDomination

/-! At positive total diffusion time, the square mean of a truncated
cubic sum on a short bridge window is bounded by the window length
times the cube of the lattice step time. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 15000000 in
theorem exists_crossoverCompactBridgeCubicWindow_le (k : ℕ) (hk : 0<k)
    {TMin TMax δ s r : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) (hδ : 0<δ)
    (hs : 0<s) (hhalf : 1/2≤r) (hr : r<1) :
    ∃ (ζ : G[k]→M[k]) (ε C : ℝ),
      0<ε ∧ ε≤δ ∧ 0<C ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∃ A>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ 6 η ∧ eLpNorm ζ 6 η≤ENNReal.ofReal (A*Real.sqrt t)) ∧
      ∀ {t : ℝ},0<t → t≤1 → ∀ (l m : ℕ) (hm : 3*m≤2*(l+1)),
        TMin≤(l+1:ℝ)*t → (l+1:ℝ)*t≤TMax →
        ∀ (a : ℝ),|a|≤r → ∀ (N : ℕ) (start : Fin (l+1)) (S : Finset (Fin m)),
        (∀ i∈S,N≤ i.val) →
        let ν := ginibreSpectralHeatBridge k t l
        let e := ginibreCyclicWindowIndex (show m≤l+1 by omega) start
        let F (x : Fin (l+1)→G[k]) := ∑ i∈S,ginibreCyclicAngularCubic a N (ζ ∘ x) (e i)
        MemLp F 2 ν ∧ (∫ x,(F x)^2 ∂ν)≤C*(m:ℝ)*t^3 := by
  obtain ⟨ε,ζ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hNorm,hMom⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk δ s hδ hs
  obtain ⟨A,hA,hLp⟩ := hMom 6 (by decide)
  have hLo : 0<TMin/3 := by positivity
  have hLe : TMin/3≤TMax := by linarith only [hMin,hMax]
  obtain ⟨c,hc,C,hC,hBounds⟩ := exists_crossoverCompactHeat_return_bounds k hLo hLe
  let D := (C/c)*(384*(k:ℝ)*(A/(1-r))^3)^2*(2*(1-r)⁻¹)
  have hD : 0<D := by
    have hR := sub_pos.mpr hr
    have hK : 0<(k:ℝ) := Nat.cast_pos.mpr hk
    unfold D
    positivity
  refine ⟨ζ,ε,D,hε,hε',hD,hζ,hOdd,hHerm,hExp,hZero,hNorm,
    ⟨A,hA,fun t ht ht₁ ↦ (hLp t ht ht₁).2⟩,?_⟩
  intro t ht ht₁ l m hm hTot₁ hTot₂ a ha N start S hS
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show m≤l by omega)
  intro ν e F
  have hWin : ((m+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) :=
    by exact_mod_cast (show m+n+1≤3*(n+1) by omega)
  let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
  let ρ := η.map ζ
  let v := A*Real.sqrt t
  have hP : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  obtain ⟨hNeg,hMem,hMemBound⟩ := hLp t ht ht₁
  let : TopologicalSpace.PseudoMetrizableSpace (M[k]) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k→Fin k→ℂ))
  let : SecondCountableTopology (M[k]) :=
    inferInstanceAs (SecondCountableTopology (Fin k→Fin k→ℂ))
  let : ContinuousENorm (M[k]) := {
    toENorm := inferInstance
    continuous_enorm := by
      change Continuous (fun X : M[k] ↦ ‖X‖ₑ)
      simp_rw [← ofReal_norm]
      exact ENNReal.continuous_ofReal.comp continuous_norm }
  have hρMem : MemLp (id : M[k]→M[k]) 6 ρ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hζ.aemeasurable).mpr hMem
  have hρNorm : eLpNorm (id : M[k]→M[k]) 6 ρ≤ENNReal.ofReal v := by
    rw [eLpNorm_map_measure continuous_id.aestronglyMeasurable hζ.aemeasurable]
    exact hMemBound
  let R := (n+1:ℝ)*t
  let T := (((m+n:ℕ)+1:ℝ)*t)
  have hRT : R≤T := by dsimp only [R,T]; push_cast; nlinarith only [Nat.cast_nonneg (α:=ℝ) m,ht]
  have hRT₁ : T≤3*R := by
    simpa only [R,T,mul_assoc] using mul_le_mul_of_nonneg_right hWin ht.le
  have hRi : R∈Icc (TMin/3) TMax := ⟨by linarith only [hTot₁,hRT₁],hRT.trans hTot₂⟩
  have hTi : T∈Icc (TMin/3) TMax := ⟨hRi.1.trans hRT,hTot₂⟩
  have hU := (hBounds R hRi).2
  have hL := (hBounds T hTi).1
  have hh := memLp_and_integral_sq_ginibreBridgeAngularWindow_le
    k (ginibreSpectralHeatKernel k) (measurable_ginibreSpectralHeatKernel k)
    (ginibreKernelConvolutionSemigroup_spectralHeat k) ginibreSpectralHeatKernel_inv
    (fun t _ u ↦ ginibreSpectralHeatKernel_ne_top k t u)
    ht (q:=0) (by norm_num) hc hC.le m n hWin
    (by simpa only [R,Real.rpow_zero,div_one] using hU)
    (by simpa only [T,Real.rpow_zero,div_one] using hL)
    ζ hζ hP (show 0≤v by unfold v; positivity) ha hhalf hr N start S hS hNeg hρMem hρNorm
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  have hRoot : (Real.sqrt t)^6=t^3 := by
    rw [show (6:ℕ)=2*3 by decide,pow_mul,Real.sq_sqrt ht.le]
  simp only [D,Real.rpow_zero,mul_one,v,div_eq_mul_inv]
  calc
    _ = (C*c⁻¹)*(384*(k:ℝ)*(A*(1-r)⁻¹)^3)^2*(2*(1-r)⁻¹)*m*(Real.sqrt t)^6 := by ring
    _ = _ := by rw [hRoot]

end NHBandPoisson
