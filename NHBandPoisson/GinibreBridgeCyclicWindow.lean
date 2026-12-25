module

public import NHBandPoisson.GinibreBridgeWindowDomination
public import NHBandPoisson.GinibreCyclicAngularWindow
public import NHBandPoisson.GinibreFiniteProductDensity
public import NHBandPoisson.UnitaryHaarSymmetries

/-! Bridge rotation transfers prefix domination to any contiguous
cyclic window, including windows crossing the original cut. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurePreserving_ginibreNormalizedClosedBridge_windowRotate
    (μ : Measure G) [SigmaFinite μ] [IsInvInvariant μ] [IsMulRightInvariant μ]
    (p : ℝ → G → ℝ≥0∞) {τ : ℝ} (hp : Measurable (p τ)) (n : ℕ) (s : Fin (n+1)) :
    let ν := ginibreNormalizedClosedBridge μ p τ n
    MeasurePreserving (fun x : Fin (n+1) → G ↦ x ∘ finCycle s) ν ν := by
  let ν := ginibreNormalizedClosedBridge μ p τ n
  let R (x : Fin (n+1) → G) := x ∘ finRotate (n+1)
  have hR : MeasurePreserving R ν ν := by
    cases n with
    | zero =>
      have h : R = id := by
        funext x i
        exact congrArg x (Subsingleton.elim (finRotate 1 i) i)
      rw [h]
      exact MeasurePreserving.id _
    | succ n => exact measurePreserving_ginibreNormalizedClosedBridge_rotate μ p hp n
  have hPow (d : ℕ) : MeasurePreserving (fun x : Fin (n+1) → G ↦ x ∘ ((finRotate (n+1))^[d])) ν ν := by
    induction d with
    | zero => exact MeasurePreserving.id _
    | succ d ih =>
      have he : (fun x : Fin (n+1) → G ↦ x ∘ ((finRotate (n+1))^[d+1])) =
          (fun x : Fin (n+1) → G ↦ x ∘ ((finRotate (n+1))^[d])) ∘ R := by
        funext x i
        change x (((finRotate (n+1))^[d+1]) i)=x (finRotate (n+1) (((finRotate (n+1))^[d]) i))
        rw [Function.iterate_succ_apply']
      rw [he]
      exact ih.comp hR
  rw [finCycle_eq_finRotate_iterate]
  exact hPow s.val

theorem lintegral_ginibreNormalizedUnitaryBridge_window_le_of_peak
    (k : ℕ) (p : ℝ → ComplexUnitary (Fin k) → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t))
    (hSG : ginibreKernelConvolutionSemigroup (complexUnitaryHaar (Fin k)) p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    {τ q c C : ℝ} (hτ : 0<τ) (hq : 0≤q) (hc : 0<c) (hC : 0≤C) (m n : ℕ)
    (hWindow : ((m+n:ℕ)+1:ℝ)≤3*(n+1:ℝ))
    (hUpper : (p ((n+1:ℝ)*τ) 1).toReal≤C/(((n+1:ℝ)*τ)^q))
    (hLower : c/((((m+n:ℕ)+1:ℝ)*τ)^q)≤(p (((m+n:ℕ)+1:ℝ)*τ) 1).toReal)
    (s : Fin (m+n+1)) (g : (Fin m → ComplexUnitary (Fin k)) → ℝ≥0∞) (hg : Measurable g) :
    let η := (complexUnitaryHaar (Fin k)).withDensity (p τ)
    let e := ginibreCyclicWindowIndex (show m ≤ m+n+1 by omega) s
    (∫⁻ x, g (x ∘ e) ∂ginibreNormalizedClosedBridge (complexUnitaryHaar (Fin k)) p τ (m+n)) ≤
      ENNReal.ofReal ((C/c)*3^q) * ∫⁻ x, g x ∂Measure.pi (fun _ : Fin m ↦ η) := by
  let μ := complexUnitaryHaar (Fin k)
  let ν := ginibreNormalizedClosedBridge μ p τ (m+n)
  let η := μ.withDensity (p τ)
  have : IsInvInvariant μ := ⟨(measurePreserving_inv_complexUnitaryHaar (I:=Fin k)).map_eq⟩
  have : SigmaFinite η := SigmaFinite.withDensity_of_ne_top' (hFinite τ hτ)
  let e₀ (i : Fin m) : Fin (m+n+1) := Fin.castSucc (Fin.castAdd n i)
  let F (x : Fin (m+n+1) → ComplexUnitary (Fin k)) := g (x ∘ e₀)
  have hF : Measurable F := hg.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e₀ i))
  have hRot := measurePreserving_ginibreNormalizedClosedBridge_windowRotate μ p (hMeas τ) (m+n) s
  have hComp := hRot.lintegral_comp hF
  have hPrefix := lintegral_ginibreNormalizedUnitaryBridge_prefix_le_of_peak k p hMeas hSG hSym hFinite
    hτ hq hc hC m n hWindow hUpper hLower g hg
  change (∫⁻ x, F (x ∘ finCycle s) ∂ν) ≤
    ENNReal.ofReal ((C/c)*3^q) * ∫⁻ x, g x ∂Measure.pi (fun _ : Fin m ↦ η)
  rw [hComp]
  rw [show Measure.pi (fun _ : Fin m ↦ η) =
      (Measure.pi (fun _ : Fin m ↦ μ)).withDensity (fun x ↦ ∏ i : Fin m, p τ (x i)) from
    pi_withDensity_eq_withDensity_fin _ _ (fun _ ↦ hMeas τ)]
  have hMeasProd : Measurable (fun x : Fin m → ComplexUnitary (Fin k) ↦ ∏ i, p τ (x i)) :=
    Finset.measurable_fun_prod _ (fun i _ ↦ (hMeas τ).comp (measurable_pi_apply i))
  rw [lintegral_withDensity_eq_lintegral_mul _ hMeasProd hg]
  have hSwitch : (∫⁻ x, (∏ i : Fin m, p τ (x i))*g x
      ∂Measure.pi (fun _ : Fin m ↦ μ)) =
      ∫⁻ x, g x*(∏ i : Fin m, p τ (x i)) ∂Measure.pi (fun _ : Fin m ↦ μ) :=
    lintegral_congr fun x ↦ mul_comm _ _
  change (∫⁻ x, F x ∂ν) ≤
    ENNReal.ofReal ((C/c)*3^q) *
      ∫⁻ x, (∏ i : Fin m, p τ (x i))*g x ∂Measure.pi (fun _ : Fin m ↦ μ)
  rw [hSwitch]
  exact hPrefix

end NHBandPoisson
