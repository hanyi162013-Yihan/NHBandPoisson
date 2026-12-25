module

public import NHBandPoisson.GinibreAngularTracePhase
public import NHBandPoisson.GinibreClippedLogNorm
public import NHBandPoisson.GinibreClosedHaarHeightReadout
public import NHBandPoisson.GinibreHeatChartOriginalMaximum
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! A small maximum displacement forces the angular trace of a closed
logarithmic path to vanish. The complement has polynomial heat-bridge tails. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

theorem exists_ginibreAngularTrace_eq_zero_of_prefixMaximum (k : ℕ) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ l : ℕ, ∀ γ : Fin (l+1) → G[k],
      ginibreOrderedFinProduct γ=1 → ginibreHeatPrefixMaximum γ<ρ →
      ∀ Ξ : Fin (l+1) → M[k], (∀ i, (Ξ i).IsHermitian) →
      (∀ i, ginibreMatrixExponential (Complex.I • Ξ i)=(γ i).val) →
      (∀ i, |(Ξ i).trace.re|≤Real.pi/2) → (∑ i, (Ξ i).trace.re)=0 := by
  let s := Real.pi/(2*((k:ℝ)+1))
  have hs : 0<s := by unfold s; positivity
  obtain ⟨ε,A,ζ,hε,_,_,_,_,hHerm,hExp,_,_,hNorm⟩ :=
    exists_ginibreClippedUnitaryLog_energy (k:=k) (show 0<(1:ℝ) by norm_num) hs
  refine ⟨Real.sqrt ε,Real.sqrt_pos.2 hε,?_⟩
  intro l γ hClosed hMax Ξ hΞ he hΞsmall
  let V := ginibreClosedHeightReadout 1 γ
  have hPrefix (i : Fin (l+1)) : ginibreUnitaryChordalLength (V i)≤ginibreHeatPrefixMaximum γ := by
    unfold V ginibreClosedHeightReadout
    rw [one_mul]
    exact ginibreUnitaryChordalLength_prefix_le_maximum γ i.isLt.le
  have hE (i : Fin (l+1)) : ginibreAngularStepEnergy (V i)<ε :=
    (Real.sqrt_lt (ginibreAngularStepEnergy_nonneg _) (Real.sqrt_nonneg ε)).mp
      ((hPrefix i).trans_lt hMax) |>.trans_eq (Real.sq_sqrt hε.le)
  have hs' (i : Fin (l+1)) : |(ζ (V i)).trace.re|≤Real.pi/2 := by
    calc
      _ ≤ (k:ℝ)*‖ζ (V i)‖ :=
        (Complex.abs_re_le_norm _).trans (norm_trace_le_card_mul_ginibreMatrixOperatorNorm _)
      _ ≤ ((k:ℝ)+1)*s := mul_le_mul (by linarith) (hNorm _) (norm_nonneg _) (by positivity)
      _ = _ := by unfold s; field_simp
  refine sum_ginibreAngularTrace_eq_zero_of_traceBounds (finRotate (l+1))
    (fun i ↦ (V i).val) (fun i ↦ ζ (V i)) Ξ (fun i ↦ hHerm (V i)) hΞ
    (fun i ↦ (hExp (V i) (hE i)).2) ?_ hs' hΞsmall
  intro i
  change ginibreMatrixExponential (Complex.I • Ξ i)=(V i).val⁻¹*(V (finRotate (l+1) i)).val
  rw [he]
  have hV := congrArg (fun u : G[k] ↦ u.val) (congrFun (ginibreCyclicHeightIncrements_readout 1 γ hClosed) i)
  have hv : ((V i)⁻¹).val=(V i).val⁻¹ :=
    (Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem (V i).property)).symm
  change (((V i)⁻¹).val*(V (finRotate (l+1) i)).val)=(γ i).val at hV
  rw [hv] at hV
  exact hV.symm

theorem ginibre_measure_ge_of_eLpNorm_two_mul_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : ∀ x, 0≤f x) {j : ℕ} (hj : 0<j) {t A ρ : ℝ}
    (ht : 0≤t) (hA : 0≤A) (hρ : 0<ρ)
    (h : eLpNorm f ((2*j:ℕ):ℝ≥0∞) μ≤ENNReal.ofReal (A*Real.sqrt t)) :
    μ {x | ρ≤f x}≤ENNReal.ofReal ((A/ρ)^(2*j)*t^j) := by
  let p : ℝ≥0∞ := ((2*j:ℕ):ℝ≥0∞)
  have hp : p≠0 := by unfold p; exact_mod_cast (show 2*j≠0 by omega)
  have hpt : p≠⊤ := ENNReal.natCast_ne_top _
  have hρ' : ENNReal.ofReal ρ≠0 := (ENNReal.ofReal_pos.mpr hρ).ne'
  have he : {x | ENNReal.ofReal ρ≤‖f x‖ₑ}={x | ρ≤f x} := by
    ext x
    change ENNReal.ofReal ρ≤‖f x‖ₑ ↔ ρ≤f x
    rw [← ofReal_norm,Real.norm_of_nonneg (hf x)]
    exact ENNReal.ofReal_le_ofReal_iff (hf x)
  have hb := meas_ge_le_mul_pow_eLpNorm_enorm μ hp hpt (f:=f) hρ'
    (fun htop ↦ (ENNReal.ofReal_ne_top htop).elim)
  rw [he] at hb
  apply hb.trans
  apply (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h ENNReal.toReal_nonneg)).trans_eq
  have hpR : p.toReal=((2*j:ℕ):ℝ) := ENNReal.toReal_natCast _
  rw [hpR,ENNReal.rpow_natCast,ENNReal.rpow_natCast,← mul_pow,
    ← ENNReal.ofReal_inv_of_pos hρ,← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.le),← ENNReal.ofReal_pow (by positivity)]
  congr 1
  have htPow : (Real.sqrt t)^(2*j)=t^j := by rw [pow_mul,Real.sq_sqrt ht]
  rw [show ρ⁻¹*(A*Real.sqrt t)=(A/ρ)*Real.sqrt t by ring,mul_pow,htPow]

theorem exists_ginibre_measure_angularTrace_ne_zero_le (k : ℕ) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
      {l : ℕ} (γ : X → Fin (l+1) → G[k]) (Ξ : X → Fin (l+1) → M[k])
      {j : ℕ} (_hj : 0<j) {t A : ℝ} (_ht : 0≤t) (_hA : 0≤A),
      (∀ᵐ x ∂μ, ginibreOrderedFinProduct (γ x)=1) →
      (∀ᵐ x ∂μ, ∀ i, (Ξ x i).IsHermitian ∧
        ginibreMatrixExponential (Complex.I • Ξ x i)=(γ x i).val ∧ |(Ξ x i).trace.re|≤Real.pi/2) →
      eLpNorm (fun x ↦ ginibreHeatPrefixMaximum (γ x)) ((2*j:ℕ):ℝ≥0∞) μ≤
        ENNReal.ofReal (A*Real.sqrt t) →
      μ {x | (∑ i, (Ξ x i).trace.re) ≠ 0}≤ENNReal.ofReal ((A/ρ)^(2*j)*t^j) := by
  obtain ⟨ρ,hρ,hChart⟩ := exists_ginibreAngularTrace_eq_zero_of_prefixMaximum k
  refine ⟨ρ,hρ,?_⟩
  intro X _ μ l γ Ξ j hj t A ht hA hClosed hΞ hMax
  apply le_trans (measure_mono_ae (t:={x | ρ≤ginibreHeatPrefixMaximum (γ x)}) ?_)
    (ginibre_measure_ge_of_eLpNorm_two_mul_le μ _ (fun x ↦ ginibreHeatPrefixMaximum_nonneg (γ x))
      hj ht hA hρ hMax)
  filter_upwards [hClosed,hΞ] with x hCx hXx
  intro hNe
  by_contra! hSmall
  exact hNe (hChart l (γ x) hCx hSmall (Ξ x)
    (fun i ↦ (hXx i).1) (fun i ↦ (hXx i).2.1) (fun i ↦ (hXx i).2.2))

set_option maxHeartbeats 7500000 in
theorem exists_ginibreHeatChart_angular_winding_tail (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R s : ℝ, 0<R ∧ 0<s ∧ ∀ b D : ℝ, 0≤b → b<1 → 0<D →
      ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, 2≤j → ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ →
      ∀ l : ℕ, 1≤l → (l+1:ℝ)*τ≤T → ∀ q ∈ Icc (0:ℝ) qMax,
      ∀ ε : ℝ, ∀ ζ : G[k] → M[k], Measurable ζ →
      (∀ v, (ζ v).IsHermitian ∧ ‖ζ v‖≤s) →
      (∀ v, ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      (∀ v, ε≤ginibreAngularStepEnergy v → ζ v=0) →
      let Ω := Fin (l+1) → G[k]
      let S : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
      let ν := ginibreSpectralHeatBridge k τ l
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ∀ ξ : Ω → Fin (l+1) → M[k], Measurable ξ →
      ∀ hHerm : ∀ x i, (ξ x i).IsHermitian,
      (∀ x i, ‖ξ x i‖≤R) →
      (∀ x, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=ζ ∘ x) →
      (∀ x i, ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) →
      ν.restrict S {x | (∑ i, (ξ x i).trace.re) ≠ 0}≤ENNReal.ofReal (C*((l+1:ℝ)*τ)^j) := by
  obtain ⟨ρ,hρ,hWinding⟩ := exists_ginibre_measure_angularTrace_ne_zero_le k
  obtain ⟨R₀,s,hR₀,hs,H⟩ := exists_ginibreHeatChart_original_maximum_le k hk hq₀ hq₁
  let R := min R₀ (Real.pi/(2*((k:ℝ)+1)))
  have hR : 0<R := lt_min hR₀ (by positivity)
  refine ⟨R,s,hR,hs,fun b D hb hb₁ hD ↦ ?_⟩
  obtain ⟨T,hT,H'⟩ := H b D hb hb₁ hD
  refine ⟨T,hT,fun j hj ↦ ?_⟩
  obtain ⟨A,hA,H''⟩ := H' j hj
  refine ⟨(A/ρ)^(2*j),by positivity,?_⟩
  intro τ hτ l hl hTime q hq ε ζ hζ hz hExp hZero Ω S ν p β₀ β₁ ξ hξ hHerm hξR hTransfer hMem
  let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
  obtain ⟨_,hClosed,hBound⟩ := H'' τ hτ l hl hTime q hq ε ζ hζ hz hExp hZero
    ξ hξ hHerm (fun x i ↦ (hξR x i).trans (min_le_left _ _)) hTransfer hMem
  apply hWinding (ν.restrict S) γ ξ (by omega : 0<j) (by positivity : 0≤(l+1:ℝ)*τ) hA.le hClosed _ hBound
  filter_upwards [] with x
  intro i
  refine ⟨hHerm x i,rfl,?_⟩
  calc
    _ ≤ (k:ℝ)*‖ξ x i‖ :=
      (Complex.abs_re_le_norm _).trans (norm_trace_le_card_mul_ginibreMatrixOperatorNorm _)
    _ ≤ ((k:ℝ)+1)*(Real.pi/(2*((k:ℝ)+1))) :=
      mul_le_mul (by linarith) ((hξR x i).trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

end NHBandPoisson
