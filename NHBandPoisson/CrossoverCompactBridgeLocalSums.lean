module

public import NHBandPoisson.CrossoverCompactBridgeProperWindow
public import NHBandPoisson.CrossoverIndependentLocalSums

/-! The compact heat bridge preserves the variance order of centered
finite-memory scores on a proper arc. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_memLp_and_integral_sq_crossoverCompactBridgeWindow_le
    (k : ℕ) {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) :
    ∃ D>0,∀ {t : ℝ},0<t → ∀ (l m : ℕ) (hm : m≤l),
      l+1≤3*(l+1-m) → TMin≤(l+1:ℝ)*t → (l+1:ℝ)*t≤TMax →
      ∀ (start : Fin (l+1)) (F : (Fin m→G[k])→ℝ),Measurable F →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let P := Measure.pi (fun _ : Fin m ↦ η)
      let ν := ginibreSpectralHeatBridge k t l
      let Y (x : Fin (l+1)→G[k]) := F (fun i ↦ x (ginibreCyclicWindowIndex (hm.trans (Nat.le_succ _)) start i))
      MemLp F 2 P → MemLp Y 2 ν ∧ (∫ x,(Y x)^2 ∂ν)≤D*(∫ x,(F x)^2 ∂P) := by
  have ha : 0<TMin/3 := by positivity
  have hAb : TMin/3≤TMax := by linarith only [hMin,hMax]
  obtain ⟨D,hD,hDom⟩ := exists_crossoverCompactBridge_window_bound k ha hAb
  refine ⟨D,hD,?_⟩
  intro t ht l m hm hShort hT₁ hT₂ start F hF η P ν Y hF₂
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hShort' : m+n+1≤3*(n+1) := by omega
  have hR : TMin/3≤(n+1:ℝ)*t := by
    have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hShort' : (((m+n:ℕ)+1):ℝ)≤3*(n+1:ℝ)) ht.le
    linarith only [hT₁,h]
  have hY : Measurable Y := hF.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
  have hUp := hDom t ht m n (by exact_mod_cast hShort') hR hT₂ start
    (fun x ↦ ENNReal.ofReal ((F x)^2)) ((hF.pow_const 2).ennreal_ofReal)
  have hRight : (∫⁻ x,ENNReal.ofReal ((F x)^2) ∂P)=ENNReal.ofReal (∫ x,(F x)^2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq hF₂.aestronglyMeasurable).mp hF₂)
      (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hQ : (∫⁻ x,ENNReal.ofReal ((Y x)^2) ∂ν)≤ENNReal.ofReal (D*(∫ x,(F x)^2 ∂P)) := by
    change (∫⁻ x,ENNReal.ofReal ((Y x)^2) ∂ν)≤
      ENNReal.ofReal D*(∫⁻ x,ENNReal.ofReal ((F x)^2) ∂P) at hUp
    rwa [hRight,← ENNReal.ofReal_mul hD.le] at hUp
  have hYnonneg : 0≤ᵐ[ν] fun x ↦ (Y x)^2 := ae_of_all _ fun _ ↦ sq_nonneg _
  have hYi : Integrable (fun x ↦ (Y x)^2) ν :=
    ⟨(hY.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hYnonneg).mpr
      (hQ.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr hYi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hYnonneg (hY.pow_const 2).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ).trans_eq (ENNReal.toReal_ofReal
    (mul_nonneg hD.le (integral_nonneg fun _ ↦ sq_nonneg _)))

theorem exists_memLp_and_integral_sq_crossoverCompactBridgeLocalSum_le
    (k : ℕ) {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) :
    ∃ D>0,∀ {t : ℝ},0<t → ∀ (l m : ℕ) (hm : m≤l),
      l+1≤3*(l+1-m) → TMin≤(l+1:ℝ)*t → (l+1:ℝ)*t≤TMax →
      ∀ (start : Fin (l+1)) (N : ℕ) (f : Fin m→(Fin m→G[k])→ℝ),
      (∀ i,Measurable (f i)) →
      (∀ i z w,(∀ j : Fin m,i.val-N ≤ j.val → j.val ≤ i.val → z j=w j) → f i z=f i w) →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let P := Measure.pi (fun _ : Fin m ↦ η)
      let ν := ginibreSpectralHeatBridge k t l
      let Y (x : Fin (l+1)→G[k]) := ∑ i,(f i (fun j ↦
        x (ginibreCyclicWindowIndex (hm.trans (Nat.le_succ _)) start j))-∫ z,f i z ∂P)
      (∀ i,MemLp (f i) 2 P) → ∀ {B : ℝ},0≤B → (∀ i,variance (f i) P≤B) →
      MemLp Y 2 ν ∧ (∫ x,(Y x)^2 ∂ν)≤D*((m:ℝ)*((2:ℝ)^N*B)*4) := by
  obtain ⟨D,hD,hDom⟩ := exists_memLp_and_integral_sq_crossoverCompactBridgeWindow_le k hMin hMax
  refine ⟨D,hD,?_⟩
  intro t ht l m hm hShort hT₁ hT₂ start N f hf hRead η P ν Y hLp B hB hVar
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  let : Zero G[k] := ⟨1⟩
  let F (z : Fin m→G[k]) := ∑ i,(f i z-∫ u,f i u ∂P)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦ (hf i).sub_const _
  have hInd (i j : Fin m) (h : N < Nat.dist i.val j.val) : IndepFun (f i) (f j) P :=
    indepFun_crossover_backwardWindows η N f hf hRead h
  have hF₂ : MemLp F 2 P ∧ (∫ x,(F x)^2 ∂P)≤(m:ℝ)*((2:ℝ)^N*B)*4 :=
    memLp_and_integral_sq_crossoverCenteredLocalSum_le P N f hLp hInd hB hVar
  have hY := hDom ht l m hm hShort hT₁ hT₂ start F hF hF₂.1
  exact ⟨hY.1,hY.2.trans (mul_le_mul_of_nonneg_left hF₂.2 hD.le)⟩

end NHBandPoisson
