module

public import NHBandPoisson.GinibreSpecialRadialReplacement
public import NHBandPoisson.GinibreOutsideChartIntegrand
public import NHBandPoisson.GinibreOrdinarySchurComplement

/-! Restore the ordinary factors and the exact prefactor of the conditional radial replacement. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {l k n m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "P" => Fin (k*l)
local notation "R" => Fin k ⊕ Fin m
local notation "M" => Matrix F F ℂ

def ginibreRingRadialShift (z : F → ℂ) (Y : J → ComplexUnitary F) (i : J) : M :=
  Matrix.diagonal z * (ginibreRingAngularLower Y i)⁻¹ * (Matrix.diagonal z)ᴴ * (Y i).valᴴ

def ginibreRingRadialAngularFactor (Y : J → ComplexUnitary F) (i : J) : M :=
  ginibreRingAngularLower Y i * (Y i).val

def ginibreRingSpecialRadialFactor (z : F → ℂ) (A : M) (Q : Matrix I F ℂ)
    (U : Matrix I P ℂ) (X : J → M) (Y : J → ComplexUnitary F) : ℂ :=
  (ginibreFormalSpecialMatrix (RingHom.id ℂ)
    (ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A) z
    (fun i ↦ Uᴴ*ginibreRingAmplitudeBlock i*U)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) Q U)
    (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)).det

def ginibreRingRadialReplacementPrefactor (w : ℝ) (n : ℕ) (z : F → ℂ) (Y : J → ComplexUnitary F) : ℂ :=
  (∏ i : J, (ginibreRingRadialAngularFactor Y i).det^n) *
    ∏ i : J, ((ginibreWishartTiltMass w k n).toReal:ℂ) *
      Complex.exp ((w:ℂ)*(ginibreRingRadialShift z Y i).trace)

theorem ginibreRingOrdinaryRedistributedFactor_eq_radialShift (z : F → ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) (i : J)
    (hInv : IsUnit (ginibreRingAngularLower Y i).det) :
    ginibreRingOrdinaryRedistributedFactor z X Y i =
      (ginibreRingRadialAngularFactor Y i).det*(X i+ginibreRingRadialShift z Y i).det := by
  have hEq :
      ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ ginibreRingOrdinaryWeight j i) i
        (fun j ↦ X j*(Y j).val) (fun j ↦ (Y j).valᴴ) =
      Matrix.fromBlocks (Matrix.diagonal z) (-(X i*(Y i).val)) (ginibreRingAngularLower Y i)
        (Matrix.diagonal z)ᴴ := by
    ext (a|a) (b|b) <;>
      simp only [ginibreFormalOrdinaryMatrix,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.map_apply,RingHom.id_apply,
        ginibreRingAngularLower,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
        Matrix.diagonal_conjTranspose] <;> rfl
  unfold ginibreRingOrdinaryRedistributedFactor
  rw [hEq,det_ginibreOrdinarySchurComplement _ _ _ _ hInv]
  rfl

private theorem ginibreRadialFieldNormalization_mul_prefactor {I' : Type*} [Fintype I']
    (w : ℝ) (hw : 0 < w) (n : ℕ) (Ξ : I' → M) :
    (∏ i : I', ((ginibreWishartTiltMass w k n).toReal:ℂ)*Complex.exp ((w:ℂ)*(Ξ i).trace)) *
      ginibreRadialFieldNormalization w n Ξ = 1 := by
  have hMass₀ : ginibreWishartTiltMass w k n ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (complexWishartDeterminantTiltMass_ne_zero k n)
  have hMass₁ : ginibreWishartTiltMass w k n ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top k n)
  have hMass : ((ginibreWishartTiltMass w k n).toReal:ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos hMass₀ hMass₁).ne'
  unfold ginibreRadialFieldNormalization
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hMass,one_mul,← Complex.exp_add]
  rw [show (w:ℂ)*(Ξ i).trace+(-(w:ℂ))*(Ξ i).trace=0 by ring,Complex.exp_zero]

/-- The radial replacement, with the prefactor in Equation (11.14), conditional on
the frame, triangular source and angular field. -/
theorem exists_norm_ginibreRingRadialReplacement_le_exp (hk : 0 < k)
    {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ b > 0, ∃ σ > 0, ∃ C > 0, ∃ K ≥ 1,
      ∀ (l n m : ℕ), 3 ≤ l+1 → 4*(k*k) ≤ k+n →
      ∀ (d : (Fin k ⊕ Fin m) ≃ Site (k+n) (l+1)) (u : ComplexUnitary (Fin k ⊕ Fin m))
        (Q : Matrix (Fin (l+1) × F) F ℂ) (U : Matrix (Fin (l+1) × F) (Fin (k*l)) ℂ)
        (B : Fin (l+1) → M),
      Uᴴ*U=1 →
      (∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
        ∀ a b, Q (i,a) b = B i a b) →
      ∀ (z : F → ℂ) (A : M) (Y : Fin (l+1) → ComplexUnitary F) (q : ℝ),
      (∀ a, ‖z a‖ ≤ 1) → 0 ≤ q → q ≤ qMax →
      (∀ i, IsUnit (ginibreRingAngularLower Y i).det) →
      (∀ i, ‖ginibreRingRadialShift z Y i-q • (1:M)‖ ≤ b) →
      let w : ℝ := ((k+n:ℕ):ℝ)
      let Prefactor := ginibreRingRadialReplacementPrefactor w n z Y
      let α := (1/3)*schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
      ‖(∫ X : Fin (l+1) → M, ginibreRingRedistributedIntegrand z A Q U X Y n
          ∂Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w k k)) -
        Prefactor *
          ∫ X : Fin (l+1) → M, ginibreRingSpecialRadialFactor z A Q U
            (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
            ∂Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w (k+n) k)‖ ≤
        ‖Prefactor‖*(C*((l+1:ℕ):ℝ)*K^(l+1)*Real.exp (4*(k:ℝ)*α-σ*w)) := by
  obtain ⟨b,hb,σ,hσ,C,hC,K,hK,h⟩ := exists_norm_ginibreSpecialRadialReplacement_le_exp hk hqMax₀ hqMax
  refine ⟨b,hb,σ,hσ,C,hC,K,hK,?_⟩
  intro l n m hL hn d u Q U B hU hB z A Y q hz hq hq' hInv hShift w Prefactor α
  let Ξ := ginibreRingRadialShift z Y
  let Γ := ginibreRingRadialAngularFactor Y
  let Sp := ginibreRingSpecialRadialFactor z A Q U
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
  let V (i : Fin (l+1)) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
  let N := ginibreRadialFieldNormalization w n Ξ
  let F₀ := ∏ i : Fin (l+1), (Γ i).det^n
  let F₁ := ∏ i : Fin (l+1), ((ginibreWishartTiltMass w k n).toReal:ℂ)*Complex.exp ((w:ℂ)*(Ξ i).trace)
  let old := ∫ X : Fin (l+1) → M, Sp X Y*(∏ i, ((X i+Ξ i).det)^n)
    ∂Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w k k)
  let new := ∫ X : Fin (l+1) → M, Sp (fun i ↦ X i-Ξ i) Y
    ∂Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w (k+n) k)
  have hw : 0 < w := Nat.cast_pos.mpr (by omega)
  obtain ⟨hα,hD,hE,hE',hV,hV'⟩ := ginibreRingSpecialEnvelopeData hL d u Q U B hU hB A
  let T := ginibreSiteAmplitudeRows U
  have hT := ginibreSiteAmplitudeRows_norm_sq_sum U hU
  have hT' : (∑ i : Fin (l+1), ∑ a : F, ∑ p : Fin (k*l), ‖(T i)ᴴ p a‖^2) ≤ ((k*l:ℕ):ℝ) := by
    simpa only [Matrix.conjTranspose_apply,norm_star] using hT.le
  have hLR : k*l ≤ (l+1)*k := by rw [Nat.mul_comm k l]; exact Nat.mul_le_mul_right _ (by omega)
  have hRep := h (l+1) (k*l) (by omega) hLR n hn q hq hq' Ξ hShift
    D z (fun i ↦ (T i)ᴴ) T V (fun i ↦ (Y i).val) (fun i ↦ (Y i).valᴴ) α hα hD hz hV hV'
    (fun i a b ↦ norm_complexUnitary_entry_le_one (Y i) a b)
    (fun i a b ↦ by rw [Matrix.conjTranspose_apply,norm_star]; exact norm_complexUnitary_entry_le_one (Y i) b a)
    hT' hT.le
  have hSp (X : Fin (l+1) → M) :
      (ginibreFormalSpecialMatrix (RingHom.id ℂ) D z (fun i ↦ (T i)ᴴ*T i) V
        (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)).det = Sp X Y := by
    simp only [T,← ginibreRingAmplitudeBlock_compress_rows]
    rfl
  dsimp only at hRep
  simp_rw [hSp] at hRep
  change ‖N*old-new‖ ≤ _ at hRep
  have hOld :
      (∫ X : Fin (l+1) → M, ginibreRingRedistributedIntegrand z A Q U X Y n
        ∂Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w k k)) = F₀*old := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun X ↦ by
      have hFact : ginibreRingRedistributedIntegrand z A Q U X Y n =
          Sp X Y*∏ i, (ginibreRingOrdinaryRedistributedFactor z X Y i)^n := rfl
      change ginibreRingRedistributedIntegrand z A Q U X Y n = F₀*(Sp X Y*_)
      rw [hFact]
      have hO (i : Fin (l+1)) : ginibreRingOrdinaryRedistributedFactor z X Y i =
          (Γ i).det*(X i+Ξ i).det :=
        ginibreRingOrdinaryRedistributedFactor_eq_radialShift z X Y i (hInv i)
      simp_rw [hO,mul_pow]
      rw [Finset.prod_mul_distrib]
      unfold F₀
      ring
  have hPref : Prefactor=F₀*F₁ := rfl
  have hUndo : F₁*N=1 := ginibreRadialFieldNormalization_mul_prefactor w hw n Ξ
  rw [hOld]
  change ‖F₀*old-Prefactor*new‖ ≤ _
  rw [show F₀*old-Prefactor*new = Prefactor*(N*old-new) by
    rw [hPref,mul_sub,← mul_assoc (F₀*F₁) N old,mul_assoc F₀ F₁ N,hUndo,mul_one],norm_mul]
  exact mul_le_mul_of_nonneg_left hRep (norm_nonneg _)

end NHBandPoisson
