module

public import NHBandPoisson.GinibreRingRadialPrefactorBound
public import NHBandPoisson.GinibreHaarGaussianStep

/-! The Haar integral of the radial replacement error preserves its Gaussian angular scale. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "I" => J × F
local notation "P" => Fin (k*l)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

def ginibreRingRadialReplacementError (n : ℕ) (z : F → ℂ) (A : M)
    (Q : Matrix I F ℂ) (V : Matrix I P ℂ) (Y : J → U) : ℂ :=
  let w : ℝ := ((k+n:ℕ):ℝ)
  (∫ X : J → M, ginibreRingRedistributedIntegrand z A Q V X Y n
    ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w k k)) -
  ginibreRingRadialReplacementPrefactor w n z Y *
    ∫ X : J → M, ginibreRingSpecialRadialFactor z A Q V
      (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+n) k)

theorem exists_lintegral_ginibreRingRadialReplacementError_le (hk : 0 < k)
    {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ δ > 0, ∃ c > 0, ∃ σ > 0, ∃ C > 0, ∃ K ≥ 1,
      ∀ (l n m : ℕ), 3 ≤ l+1 → 4*(k*k) ≤ k+n →
      ∀ (d : (Fin k ⊕ Fin m) ≃ Site (k+n) (l+1)) (u : ComplexUnitary (Fin k ⊕ Fin m))
        (Q : Matrix (Fin (l+1) × F) F ℂ) (V : Matrix (Fin (l+1) × F) (Fin (k*l)) ℂ)
        (B : Fin (l+1) → M),
      Vᴴ*V=1 →
      (∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
        ∀ a b, Q (i,a) b = B i a b) →
      ∀ (z : F → ℂ) (A : M) (a : ℂ) (ρ : ℝ),
      (∀ j, ‖z j‖ ≤ 1) → ‖a‖^2 ≤ qMax → 0 ≤ ρ → (∀ j, ‖z j-a‖ ≤ min δ ρ) →
      let w : ℝ := ((k+n:ℕ):ℝ)
      let α := (1/3)*schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
      let J₀ := ((l+1:ℕ):ℝ)*(w*((k:ℝ)*‖a‖^2+4*(k:ℝ)^5*ρ)+(k:ℝ)*Real.log 2)
      (∫⁻ Y : Fin (l+1) → U, (ginibreRingAngularChart δ).indicator
          (fun Y ↦ ENNReal.ofReal ‖ginibreRingRadialReplacementError n z A Q V Y‖) Y
          ∂Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar F)) ≤
        ENNReal.ofReal ((ginibreWishartTiltMass w k n).toReal^(l+1) *
          (C*((l+1:ℕ):ℝ)*K^(l+1))*Real.exp (J₀+4*(k:ℝ)*α-σ*w)) *
          (ENNReal.ofReal ((20*(k:ℝ)^3)^(k*k)*Real.Gamma (((k*k:ℕ):ℝ)/2+1) *
            (2*(c*w))^(-(((k*k:ℕ):ℝ)/2))))^l := by
  obtain ⟨b,hb,σ,hσ,C,hC,K,hK,hRep⟩ := exists_norm_ginibreRingRadialReplacement_le_exp hk hqMax₀ hqMax
  obtain ⟨δ₀,hδ₀,hShift⟩ := exists_ginibreRingRadialShift_chart hk hb
  obtain ⟨δ₁,hδ₁,c,hc,hLog⟩ := exists_ginibreRingAngularChart_log_le (k:=k) hqMax
  let δ := min δ₀ δ₁
  refine ⟨δ,lt_min hδ₀ hδ₁,c,hc,σ,hσ,C,hC,K,hK,?_⟩
  intro l n m hL hn d u Q V B hV hB z A a ρ hz hq hρ hOffset w α J₀
  let μ := Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar F)
  let q := ‖a‖^2
  let T := (ginibreWishartTiltMass w k n).toReal^(l+1) *
    (C*((l+1:ℕ):ℝ)*K^(l+1))*Real.exp (J₀+4*(k:ℝ)*α-σ*w)
  have hT : 0 ≤ T := by positivity
  have hw : 0 < w := Nat.cast_pos.mpr (by omega)
  have ha : ‖a‖ ≤ 1 := by nlinarith only [hq,hqMax,norm_nonneg a]
  have hDom (Y : Fin (l+1) → U) :
      (ginibreRingAngularChart δ).indicator
        (fun Y ↦ ENNReal.ofReal ‖ginibreRingRadialReplacementError n z A Q V Y‖) Y ≤
        ENNReal.ofReal T*ENNReal.ofReal (Real.exp (-(c*w)*(∑ i, ginibreRingAngularGap Y i))) := by
    by_cases hY : Y ∈ ginibreRingAngularChart δ
    · rw [indicator_of_mem hY,← ENNReal.ofReal_mul hT]
      apply ENNReal.ofReal_le_ofReal
      have hY₀ : Y ∈ ginibreRingAngularChart δ₀ := ginibreRingAngularChart_mono (min_le_left _ _) hY
      have hY₁ : Y ∈ ginibreRingAngularChart δ₁ := ginibreRingAngularChart_mono (min_le_right _ _) hY
      have hShift' := hShift l hL Y a z ha hz
        (fun j ↦ ((hOffset j).trans (min_le_left _ _)).trans (min_le_left _ _))
        (fun i ↦ (hY₀ i).1) (fun i ↦ (hY₀ i).2)
      have hR := hRep l n m hL hn d u Q V B hV hB z A Y q hz (sq_nonneg _) hq
        (fun i ↦ (hShift' i).1) (fun i ↦ (hShift' i).2)
      have hP := norm_ginibreRingRadialReplacementPrefactor_le n z Y a hρ ha hz
        (fun j ↦ (hOffset j).trans (min_le_right _ _)) (hLog l hL Y hY₁ q (sq_nonneg _) hq)
      calc
        _ ≤ _ := hR
        _ ≤ ((ginibreWishartTiltMass w k n).toReal^(l+1) *
              Real.exp (J₀-c*w*(∑ i, ginibreRingAngularGap Y i))) *
              (C*((l+1:ℕ):ℝ)*K^(l+1)*Real.exp (4*(k:ℝ)*α-σ*w)) :=
          mul_le_mul_of_nonneg_right hP (by positivity)
        _ = _ := by
          unfold T
          have hExp : Real.exp (J₀-c*w*(∑ i, ginibreRingAngularGap Y i)) *
                Real.exp (4*(k:ℝ)*α-σ*w) =
              Real.exp (J₀+4*(k:ℝ)*α-σ*w)*Real.exp (-(c*w)*(∑ i, ginibreRingAngularGap Y i)) := by
            rw [← Real.exp_add,← Real.exp_add]
            congr 1
            ring
          calc
            _ = (ginibreWishartTiltMass w k n).toReal^(l+1) *
              (C*((l+1:ℕ):ℝ)*K^(l+1)) *
              (Real.exp (J₀-c*w*(∑ i, ginibreRingAngularGap Y i))*
                Real.exp (4*(k:ℝ)*α-σ*w)) := by ring
            _ = _ := by rw [hExp]; ring
    · simp [indicator_of_notMem hY]
  refine (lintegral_mono (μ:=μ) hDom).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_ginibreRingAngularPenalty_gaussian_le (l:=l) hk
    (mul_pos hc hw)) _

end NHBandPoisson
