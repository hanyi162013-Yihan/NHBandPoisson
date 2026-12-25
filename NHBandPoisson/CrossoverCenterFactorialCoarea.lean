module

public import NHBandPoisson.CrossoverCenterHierarchyInvariance
public import NHBandPoisson.CrossoverCenterCanonicalLimit
public import NHBandPoisson.CrossoverSpatialMarkedFactorialInvariance

/-! The microscopic factorial intensity has the normalized divided density on bounded windows. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "Z[" k "]" => F[k]→ℂ

def crossoverCenterFiniteFactorialDensity (k l p : ℕ) (ξ : Z[k]) : ℝ :=
  crossoverCenterFactorialDensity k
    (crossoverCenterFiniteResponse k l p (crossoverCenterFiniteResponseOrdering k l p)) ξ

def crossoverCenterMicroscopicFactorialIntensity (k l W : ℕ) : Measure Z[k] :=
  bandSpectralFactorialIntensity (matrixLaw W (l+1)) (k+1) (Real.sqrt ((l+1:ℝ)*W)) 0

private theorem crossoverSpatialDividedResponseTest_const (k l W : ℕ) (ξ : Z[k])
    (a : J[l]→ℂ) (c : ℝ≥0∞) :
    crossoverSpatialDividedResponseTest k l W ξ a (fun _ ↦ c) =
      c*crossoverSpatialDividedResponseTest k l W ξ a 1 := by
  unfold crossoverSpatialDividedResponseTest
  rw [lintegral_const_mul'' _ (measurable_crossoverSpatialDividedResponse k l W ξ a).aemeasurable]
  simp only [Pi.one_apply,one_mul]

set_option maxHeartbeats 9000000 in
theorem eventually_lintegral_crossoverCenterMicroscopicFactorialIntensity
    (k : ℕ) (l p : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 τ))
    {E : Set Z[k]} (hE : MeasurableSet E) (hB : Bornology.IsBounded E) :
    let W n := (k+1)+p n
    ∀ᶠ n in atTop,∀ (g : Z[k]→ℝ≥0∞),Measurable g → (∀ ξ∉E,g ξ=0) →
      (∫⁻ ξ,g ξ ∂crossoverCenterMicroscopicFactorialIntensity k (l n) (W n)) =
        ∫⁻ ξ,g ξ*ENNReal.ofReal (crossoverCenterFiniteFactorialDensity k (l n) (p n) ξ) := by
  intro W
  obtain ⟨B,hB₀,hDiag,_⟩ := crossoverSpatialSpectralBounds_of_isBounded k hB hE
  have hW (n : ℕ) : 0<W n := Nat.succ_pos k |>.trans_le (Nat.le_add_right _ _)
  have hWide : Tendsto W atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hp
  have hMass := eventually_crossoverSpatialTrueTangentMass_ne_zero_ne_top k l W hτ hl hWide hW hRatio
  have hInt := eventually_integrable_crossoverSpatialPinCoordinateWeight_uniform k hτ (K:=0) le_rfl hB₀
      l W hl hWide hW hRatio
  filter_upwards [hMass,hInt,hp.eventually_ge_atTop 1,hl.eventually_ge_atTop 2] with j hjMass hjInt hjp hjl g hg hs
  let n := W j*(l j+1)
  let m := n-(k+1)
  let q := n-1
  let d := crossoverCenterFiniteResponseOrdering k (l j) (p j)
  have hn : 0<n := Nat.mul_pos (hW j) (Nat.succ_pos _)
  have hp₁ : 0<p j := by omega
  have hL : 3≤l j+1 := by omega
  have hSize : (l j+1)*W j=q+1 := by dsimp only [q,n]; rw [Nat.mul_comm]; omega
  have hRank : (k+1)+m=q+1 := by
    have h : k+1≤n := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    unfold m q
    omega
  have hIn (ξ : Z[k]) (hξ : ξ∈E) :
      Integrable (crossoverSpatialPinCoordinateWeight k (l j) (W j) ξ 0)
        (crossoverSpatialPinProductMeasure k (l j) (W j)) :=
    hjInt ξ 0 (hDiag ξ hξ) (fun _ ↦ by simp)
  have hStart := lintegral_spatialMicroscopicFactorialIntensity_eq_orderedRightProfileTest k (l j) (p j) 0 g hg
  dsimp only at hStart
  have hMap :
      (matrixLaw (W j) (l j+1)).map (fun X : BandMatrix (W j) (l j+1) ↦
        X+Matrix.diagonal (fun i : Site (W j) (l j+1) ↦ crossoverSpatialMicroscopicScale (l j) (W j)*
          (0 : J[l j]→ℂ) i.1)) = matrixLaw (W j) (l j+1) := by
    simp only [Pi.zero_apply,mul_zero,Matrix.diagonal_zero,add_zero,Measure.map_id']
  rw [hMap] at hStart
  change (∫⁻ ξ,g ξ ∂crossoverCenterMicroscopicFactorialIntensity k (l j) (W j)) =
    crossoverSpatialOrderedRightProfileTest k (l j) (p j) 0 (g ∘ Prod.fst) at hStart
  rw [hStart]
  have hExpr := lintegral_ringShiftedOrderedRightProfiles_eq_normalizedSpatialResponse hSize hRank
    hp₁ hL hjMass.1 hjMass.2 0 (g ∘ Prod.fst) (hg.comp measurable_fst) E (fun ξ hξ _ ↦ hs ξ hξ) hIn
  let C := crossoverSpatialCenteredDividedPrefactor k (l j) (p j)
  let V (ξ : Z[k]) := ‖(Matrix.vandermonde ξ).det‖^2
  let b := (Real.pi^(k+1)*∏ j : F[k],(j.val.factorial:ℝ))⁻¹
  let S := ENNReal.ofReal ((n:ℝ)⁻¹^((k+1)+ginibreTriangularDimension (k+1)))
  let R (ξ : Z[k]) := crossoverSpatialDividedResponseTest k (l j) (W j) ξ 0 1
  have hN' : (l j+1:ℝ)*(W j:ℝ)=(n:ℝ) := by unfold n; push_cast; ring
  dsimp only at hExpr
  rw [hN'] at hExpr
  change crossoverSpatialOrderedRightProfileTest k (l j) (p j) 0 (g ∘ Prod.fst) =
      ∫⁻ ξ,S*ENNReal.ofReal C*ENNReal.ofReal (V ξ)*
        crossoverSpatialDividedResponseTest k (l j) (W j) ξ 0 (fun _ ↦ g ξ) at hExpr
  rw [hExpr]
  apply lintegral_congr
  intro ξ
  rw [crossoverSpatialDividedResponseTest_const]
  by_cases hξ : ξ∈E
  · have hR : R ξ≠⊤ := by
      unfold R
      have h := crossoverSpatialDividedResponseTest_one_eq_integral_re hp₁ d hL hjMass.1 hjMass.2 ξ 0 (hIn ξ hξ)
      rw [h]
      exact ENNReal.ofReal_ne_top
    have hD := crossoverSpatialFiniteDividedHaarTest_eq_calibrated k (l j) m (p j) hp₁ d hL
      hjMass.1 hjMass.2 ξ 0 1 measurable_const (hIn ξ hξ)
    have hRead : crossoverCenterFiniteResponse k (l j) (p j) d ξ =
        C/ginibreMicroscopicDividedScale (k+1) n*(R ξ).toReal := hD
    have hC : 0≤C := crossoverSpatialCenteredDividedPrefactor_nonneg k (l j) (p j)
    have hCal := inverse_power_mul_ginibreMicroscopicDividedScale (k+1) hn
    change (n:ℝ)⁻¹^((k+1)+ginibreTriangularDimension (k+1))*ginibreMicroscopicDividedScale (k+1) n=b at hCal
    have hD₀ : 0<ginibreMicroscopicDividedScale (k+1) n := ginibreMicroscopicDividedScale_pos _ hn
    have hS : (n:ℝ)⁻¹^((k+1)+ginibreTriangularDimension (k+1))=b/ginibreMicroscopicDividedScale (k+1) n :=
      (eq_div_iff hD₀.ne').mpr hCal
    have hDen : crossoverCenterFiniteFactorialDensity k (l j) (p j) ξ =
        (n:ℝ)⁻¹^((k+1)+ginibreTriangularDimension (k+1))*C*V ξ*(R ξ).toReal := by
      unfold crossoverCenterFiniteFactorialDensity crossoverCenterFactorialDensity
      rw [hRead,hS]
      unfold b
      ring
    rw [hDen,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hR]
    change S*ENNReal.ofReal C*ENNReal.ofReal (V ξ)*(g ξ*R ξ) =
      g ξ*(S*ENNReal.ofReal C*ENNReal.ofReal (V ξ)*R ξ)
    ac_rfl
  · simp only [hs ξ hξ,zero_mul,mul_zero]

end NHBandPoisson
