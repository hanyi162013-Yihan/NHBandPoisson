module

public import NHBandPoisson.GinibreBridgePrefix
public import NHBandPoisson.GinibreBridgeRotation

/-! The normalized product-closed bridge law on the full ordered set of increments. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_ginibreClosedIncrements (n : ℕ) :
    Measurable (@ginibreClosedIncrements G _ n) := by
  apply measurable_pi_iff.mpr
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [ginibreClosedIncrements,Fin.snoc_last]
    exact (measurable_ginibreOrderedFinProduct n).inv
  | cast j =>
    simp only [ginibreClosedIncrements,Fin.snoc_castSucc]
    exact measurable_pi_apply j

theorem measurable_ginibreClosedBridgeWeight {p : ℝ → G → ℝ≥0∞} {τ : ℝ} (hp : Measurable (p τ))
    (n : ℕ) : Measurable (ginibreClosedBridgeWeight p τ : (Fin n → G) → ℝ≥0∞) :=
  (measurable_ginibreBridgeTailWeight hp hp).comp (measurable_const.prodMk measurable_id)

def ginibreNormalizedClosedBridge (μ : Measure G) (p : ℝ → G → ℝ≥0∞) (τ : ℝ) (n : ℕ) :
    Measure (Fin (n+1) → G) :=
  (p ((n+1:ℝ)*τ) 1)⁻¹ •
    ((Measure.pi (fun _ : Fin n ↦ μ)).withDensity (ginibreClosedBridgeWeight p τ)).map ginibreClosedIncrements

theorem isProbabilityMeasure_ginibreNormalizedClosedBridge
    (μ : Measure G) [SigmaFinite μ] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {τ : ℝ} (hτ : 0<τ) (n : ℕ)
    (h₀ : p ((n+1:ℝ)*τ) 1≠0) (h₁ : p ((n+1:ℝ)*τ) 1≠⊤) :
    IsProbabilityMeasure (ginibreNormalizedClosedBridge μ p τ n) := by
  constructor
  rw [ginibreNormalizedClosedBridge,Measure.smul_apply,
    Measure.map_apply (measurable_ginibreClosedIncrements n) MeasurableSet.univ,
    Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_ginibreClosedBridgeWeight μ p hMeas hSG hτ n,smul_eq_mul,ENNReal.inv_mul_cancel h₀ h₁]

theorem measurePreserving_ginibreNormalizedClosedBridge_rotate
    (μ : Measure G) [SigmaFinite μ] [IsInvInvariant μ] [IsMulRightInvariant μ]
    (p : ℝ → G → ℝ≥0∞) {τ : ℝ} (hp : Measurable (p τ)) (n : ℕ) :
    let ν := ginibreNormalizedClosedBridge μ p τ (n+1)
    MeasurePreserving (fun x : Fin (n+2) → G ↦ x ∘ finRotate (n+2)) ν ν := by
  let R (x : Fin (n+2) → G) := x ∘ finRotate (n+2)
  let S := @ginibreFreeBridgeRotate G _ n
  let F := @ginibreClosedIncrements G _ (n+1)
  let ν := (Measure.pi (fun _ : Fin (n+1) ↦ μ)).withDensity (ginibreClosedBridgeWeight p τ)
  have hR : Measurable R := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (finRotate (n+2) i)
  have hF : Measurable F := measurable_ginibreClosedIncrements (n+1)
  have hS := measurePreserving_ginibreClosedBridge_rotate μ p hp n
  have hEq : R ∘ F=F ∘ S := funext fun x ↦ (ginibreClosedIncrements_freeBridgeRotate x).symm
  refine ⟨hR,?_⟩
  change Measure.map R ((p (((↑(n+1):ℝ)+1)*τ) 1)⁻¹ • ν.map F) =
    (p (((↑(n+1):ℝ)+1)*τ) 1)⁻¹ • ν.map F
  rw [Measure.map_smul _ hR.aemeasurable,Measure.map_map hR hF,hEq,← Measure.map_map hF hS.measurable,hS.map_eq]

theorem lintegral_ginibreNormalizedClosedBridge_prefix_le
    (μ : Measure G) [SigmaFinite μ] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {τ : ℝ} (hτ : 0<τ) (m n : ℕ)
    (hMax : ∀ a, p ((n+1:ℝ)*τ) a≤p ((n+1:ℝ)*τ) 1)
    (g : (Fin m → G) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g (fun i : Fin m ↦ x (Fin.castSucc (Fin.castAdd n i)))
      ∂ginibreNormalizedClosedBridge μ p τ (m+n)) ≤
      (p ((n+1:ℝ)*τ) 1 / p (((m+n:ℕ)+1:ℝ)*τ) 1) *
        ∫⁻ x : Fin m → G, g x*∏ i, p τ (x i) ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  let F (x : Fin (m+n+1) → G) := g (fun i : Fin m ↦ x (Fin.castSucc (Fin.castAdd n i)))
  let ν := Measure.pi (fun _ : Fin (m+n) ↦ μ)
  let D : (Fin (m+n) → G) → ℝ≥0∞ := ginibreClosedBridgeWeight p τ
  let A := (p (((m+n:ℕ)+1:ℝ)*τ) 1)⁻¹
  have hF : Measurable F := hg.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc (Fin.castAdd n i)))
  have hFD : F ∘ ginibreClosedIncrements = fun x ↦ g (ginibreBridgePrefix x) := by
    funext x
    simp only [F,Function.comp_apply,ginibreClosedIncrements,Fin.snoc_castSucc]
    rfl
  change (∫⁻ x, F x ∂A • (ν.withDensity D).map ginibreClosedIncrements) ≤ _
  rw [lintegral_smul_measure,lintegral_map hF (measurable_ginibreClosedIncrements _)]
  change (A * ∫⁻ x, (F ∘ ginibreClosedIncrements) x ∂ν.withDensity D) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreClosedBridgeWeight (hMeas τ) _)
    (hF.comp (measurable_ginibreClosedIncrements _)),hFD]
  have hSwap : (∫⁻ x, D x*g (ginibreBridgePrefix x) ∂ν) =
      ∫⁻ x, g (ginibreBridgePrefix x)*D x ∂ν :=
    lintegral_congr fun x ↦ mul_comm _ _
  change A*(∫⁻ x, D x*g (ginibreBridgePrefix x) ∂ν) ≤ _
  rw [hSwap]
  exact lintegral_ginibreClosedBridgePrefix_le μ p hMeas hSG hτ m n hMax g hg

end NHBandPoisson
