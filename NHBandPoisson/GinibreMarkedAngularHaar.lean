module

public import NHBandPoisson.GinibreMarkedAngularComparison
public import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating the first independent Haar height gives the orbital
integral in the marked angular partition. -/

@[expose] public noncomputable section

open Set MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 5000000 in
theorem exists_ginibreMarkedAngularHaar_uniform (k : ℕ) (hk : 0<k)
    {qMax aMax vMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1)
    (haMax : 0≤aMax) (hvMax : 0≤vMax) :
    ∃ R ε T η C : ℝ, 0<R ∧ 0<ε ∧ 0<T ∧ 0<η ∧ 0<C ∧
      ∀ (a : ℂ) (v : Fin k → ℂ), ‖a‖≤aMax → ‖v‖≤vMax →
      ∀ l : ℕ, 3≤l+1 → ∀ q ∈ Icc (0:ℝ) qMax, ∀ W : ℝ, 0<W →
      let τ := 3/(2*W*(1-q))
      let t := (l+1:ℝ)*τ
      t≤T → (l+1:ℝ)/W≤η →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      let P := ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1))
      let Ω := Fin (l+1) → G[k]
      let μ := Measure.pi (fun _ : Fin (l+1) ↦ H[k])
      ∃ F : Ω → ℂ, Continuous F ∧ F.support⊆E '' S ∧
        (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) ∧
        let f (Y : Ω) := F (ginibreCyclicHeightIncrements Y)*
          Complex.exp (ginibreCenteredMicroscopicTrace a v W Y)
        Integrable f μ ∧
          ‖(∫ Y, f Y ∂μ)-(P:ℂ)*
            (∫ U₀, Complex.exp (ginibreOrbitalTrace (Matrix.diagonal v) U₀) ∂H[k])‖
            ≤ |P| *(C*(t+Real.sqrt ((l+1:ℝ)/W))) := by
  obtain ⟨R,ε,T,η,C,hR,hε,hT,hη,hC,hComp⟩ :=
    exists_ginibreMarkedAngularComparison_uniform k hk hq₀ hq₁ haMax hvMax
  refine ⟨R,ε,T,η,C,hR,hε,hT,hη,hC,?_⟩
  intro a v ha hv l hl q hq W hW τ t ht hη' p β₀ β₁ A E S d P Ω μ
  obtain ⟨F,hF,hFS,hFOn,hI,hFiber⟩ := hComp a v ha hv l hl q hq W hW ht hη'
  refine ⟨F,hF,hFS,hFOn,?_⟩
  intro f
  let ζ := Measure.pi (fun _ : Fin l ↦ H[k])
  let c := @ginibreClosedIncrements (G[k]) _ l
  let Y (y : G[k] × (Fin l → G[k])) := ginibreClosedHeightReadout y.1 (c y.2)
  let g (y : G[k] × (Fin l → G[k])) :=
    F (c y.2)*Complex.exp (ginibreCenteredMicroscopicTrace a v W (Y y))
  let o (U₀ : G[k]) := Complex.exp (ginibreOrbitalTrace (Matrix.diagonal v) U₀)
  have ho : Integrable o H[k] :=
    (Complex.continuous_exp.comp (continuous_ginibreOrbitalTrace _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hY : MeasurePreserving Y (H[k].prod ζ) μ :=
    measurePreserving_ginibreClosedHaarHeightReadout H[k] l
  have hf : Measurable f :=
    (hF.measurable.comp measurable_ginibreCyclicHeightIncrements).mul
      (Complex.continuous_exp.measurable.comp (measurable_ginibreCenteredMicroscopicTrace a v W))
  have hg (y : G[k] × (Fin l → G[k])) : f (Y y)=g y := by
    unfold f g Y
    rw [ginibreCyclicHeightIncrements_readout _ _ (ginibreOrderedFinProduct_closedIncrements _)]
  have hgI : Integrable g (H[k].prod ζ) := hI
  have hfI : Integrable f μ := (hY.integrable_comp hf.aestronglyMeasurable).mp
    (hgI.congr (ae_of_all _ fun x ↦ (hg x).symm))
  refine ⟨hfI,?_⟩
  have he : (∫ y, f y ∂μ)=(∫ u, ∫ x, g (u,x) ∂ζ ∂H[k]) := by
    calc
      _ = (∫ y, f y ∂Measure.map Y (H[k].prod ζ)) := by rw [hY.map_eq]
      _ = ∫ y, f (Y y) ∂H[k].prod ζ := integral_map hY.measurable.aemeasurable
        (hY.map_eq.symm ▸ hf.aestronglyMeasurable)
      _ = ∫ y, g y ∂H[k].prod ζ := integral_congr_ae (ae_of_all _ hg)
      _ = _ := integral_prod g hgI
  rw [he,← integral_const_mul,← integral_sub hgI.integral_prod_left (ho.const_mul _)]
  have hB (U₀ : G[k]) : ‖(∫ x, g (U₀,x) ∂ζ)-(P:ℂ)*o U₀‖≤
      |P| *(C*(t+Real.sqrt ((l+1:ℝ)/W))) := by
    obtain ⟨e,hE,hEq⟩ := hFiber U₀
    have hEq' : (∫ x, g (U₀,x) ∂ζ)=(P:ℂ)*(o U₀+e) := hEq
    rw [hEq',mul_add,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hE (abs_nonneg _)
  have hh := norm_integral_le_of_norm_le_const (μ:=H[k]) (ae_of_all _ hB)
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using hh

end NHBandPoisson
