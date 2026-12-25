module

public import NHBandPoisson.CrossoverPhysicalResponseReindex

/-! The physical causal residual is an ordered kernel at the critical
source scale. Its response to the flat inverse converges to its zero mode. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped BigOperators Kronecker Topology

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverPhysicalOrderedCausalUpper (h : J[l]→M) (T : H) (i j : J[l]) : H :=
  crossoverPhysicalCausalTopFrame (h i)*T*(crossoverPhysicalCausalTopFrame (h j))⁻¹

def crossoverPhysicalOrderedCausalLower (h : J[l]→M) (y : J[l]→U) (T : H) (i j : J[l]) : H :=
  ((1:M) ⊗ₖ (y i).val)*(-(crossoverPhysicalOrderedCausalUpper h T j i)ᴴ)*
    ((1:M) ⊗ₖ (y j).valᴴ)

theorem crossoverPhysicalGaugedCausalResidual_eq_scaled_orderedKernel
    (x : X[l]) (y : J[l]→U) (D₀ B₀ : M) (σ : ℝ) :
    let h := ginibreFramePhysicalPrefix x
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights h
    let E := ginibreRingCausalAmplitudeResidual Q ((σ:ℂ) • B₀) D₀ σ
    let T := crossoverTensorSource D₀ B₀
    crossoverPhysicalGaugedResidual y E=(σ:ℂ) • crossoverPhysicalOrderedKernel
      (crossoverPhysicalOrderedCausalUpper h T) (crossoverPhysicalOrderedCausalLower h y T) := by
  intro h Q E T
  ext (⟨i,p⟩|⟨i,p⟩) (⟨j,q⟩|⟨j,q⟩)
  · simp [crossoverPhysicalGaugedResidual,crossoverPhysicalOrderedKernel]
  · change ginibreRingCausalSpatialBlock E i j p q =
      (σ:ℂ)*(if j < i then crossoverPhysicalOrderedCausalUpper h T i j p q else 0)
    rw [show ginibreRingCausalSpatialBlock E i j=if j < i then
      (σ:ℂ) • crossoverPhysicalOrderedCausalUpper h T i j else 0 from
      crossoverPhysicalCausal_spatial_blocks x D₀ B₀ σ i j]
    split_ifs <;> simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,mul_zero]
  · let V := (ginibreRingSiteFlavorUnitary y).val
    change ginibreRingCausalSpatialBlock (-(V*Eᴴ*Vᴴ)) i j p q =
      (σ:ℂ)*(if i < j then crossoverPhysicalOrderedCausalLower h y T i j p q else 0)
    rw [show ginibreRingCausalSpatialBlock (-(V*Eᴴ*Vᴴ)) i j=if i < j then
      (σ:ℂ) • crossoverPhysicalOrderedCausalLower h y T i j else 0 from
      crossoverPhysicalCausal_gauged_lower_spatial_blocks x y D₀ B₀ σ i j]
    split_ifs <;> simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,mul_zero]
  · simp [crossoverPhysicalGaugedResidual,crossoverPhysicalOrderedKernel]

private theorem criticalSourceScale_sq {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    ‖(((Real.sqrt (L*W))⁻¹ : ℝ):ℂ)‖^2 * L^2 = L/W := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (mul_nonneg hL.le hW.le)]
  field_simp [hL.ne',hW.ne']

theorem tendsto_crossoverPhysicalAmbientFlatResponse (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hSize : ∀ n,3≤l n+1) (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U)
    (a : ℕ→ℂ) (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {δ B : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hB : 0≤B) (D₀ B₀ : M) :
    let L n := (l n+1:ℝ)
    let σ n := (Real.sqrt (L n*W n))⁻¹
    let h n := ginibreFramePhysicalPrefix (x n)
    let T := crossoverTensorSource D₀ B₀
    let U₀ n := crossoverPhysicalOrderedCausalUpper (h n) T
    let V₀ n := crossoverPhysicalOrderedCausalLower (h n) (y n) T
    let C n := crossoverPhysicalGaugedResidual (y n)
      (ginibreRingCausalAmplitudeResidual
        (ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (h n))
        ((σ n:ℂ) • B₀) D₀ (σ n))
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let S₀ n := crossoverPhysicalZeroMode (l:=l n) (k:=k) ((1-‖a n‖^2:ℝ):ℂ)
    (∀ᶠ n in atTop,∀ i j p q,‖U₀ n i j p q‖≤B ∧ ‖V₀ n i j p q‖≤B) →
    (∀ m,∀ ε>0,∀ᶠ n in atTop,∀ i j s p q,openBlockDistance i s≤m →
      ‖U₀ n s j p q-U₀ n i j p q‖≤ε ∧ ‖V₀ n s j p q-V₀ n i j p q‖≤ε) →
    Tendsto (fun n ↦ HS ((F₀ n)⁻¹*C n-S₀ n*C n)) atTop (𝓝 0) := by
  intro L σ h T U₀ V₀ C F₀ S₀ hUV hMod
  let K n := crossoverPhysicalOrderedKernel (U₀ n) (V₀ n)
  let e n := HS ((F₀ n)⁻¹*K n-S₀ n*K n)
  have hUnscaled : Tendsto (fun n ↦ e n/(L n)^2) atTop (𝓝 0) := by
    refine (tendsto_crossoverFlatOrderedBlockResponse_error_sq l hl hSize a hδ ha hB
      U₀ V₀ hUV hMod).congr fun n ↦ ?_
    rw [show e n = _ from ginibreComplexFrobeniusSq_crossoverPhysicalFlatOrderedResponse
      (a n) (U₀ n) (V₀ n)]
  have hScaled := hTime.mul hUnscaled
  rw [mul_zero] at hScaled
  refine hScaled.congr fun n ↦ ?_
  have hC : C n=(σ n:ℂ) • K n :=
    crossoverPhysicalGaugedCausalResidual_eq_scaled_orderedKernel (x n) (y n) D₀ B₀ (σ n)
  rw [hC,Matrix.mul_smul,Matrix.mul_smul,← smul_sub]
  have hHS : HS ((σ n:ℂ) • ((F₀ n)⁻¹*K n-S₀ n*K n))=‖(σ n:ℂ)‖^2*e n := by
    simp only [e,ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,norm_mul,
      mul_pow,Finset.mul_sum]
  rw [hHS]
  have hL : 0<L n := by unfold L; positivity
  have hσ : ‖(σ n:ℂ)‖^2*(L n)^2=L n/W n := criticalSourceScale_sq hL (hW n)
  change (L n/W n)*(e n/(L n)^2)=_
  rw [← hσ]
  field_simp [hL.ne']

end NHBandPoisson
