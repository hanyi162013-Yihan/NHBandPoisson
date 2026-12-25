module

public import NHBandPoisson.GinibreSchurGramFrameLift
public import NHBandPoisson.GinibreRadialReplacementAngularIntegral
public import NHBandPoisson.GinibreConditionalChartRemoval
public import NHBandPoisson.GinibreCyclicAngularPenalty

/-! The angular integral of the radial-replacement error on the
actual retained set for arbitrary positive normalized Gram fields. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem ginibreAngularFieldFailure_compl_subset_ringAngularChart {δ θ : ℝ}
    (hδ : 0≤δ) (hθ : θ≤δ^2) :
    (ginibreAngularFieldFailure (k:=k) (l:=l) θ)ᶜ⊆ginibreRingAngularChart δ := by
  intro Y hY i
  have hE (j : J) : ginibreAngularStepEnergy (ginibreRingAngularIncrement Y j)≤δ^2 :=
    ((not_le.mp (fun hj ↦ hY ⟨j,hj⟩)).le).trans hθ
  constructor
  · apply le_of_sq_le_sq _ hδ
    refine (sq_norm_le_ginibreHilbertSchmidtSq _).trans ?_
    have h := hE ((finRotate (l+1)).symm i)
    simpa only [ginibreAngularStepEnergy,ginibreRingAngularIncrement,Equiv.apply_symm_apply] using h
  · apply le_of_sq_le_sq _ hδ
    refine (sq_norm_le_ginibreHilbertSchmidtSq _).trans ?_
    have h := hE i
    rw [← ginibreAngularStepEnergy_inv] at h
    simpa [ginibreAngularStepEnergy,ginibreRingAngularIncrement] using h

set_option maxHeartbeats 4500000 in
theorem exists_lintegral_ginibreGramRadialReplacementError_le (hk : 0<k)
    {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax : qMax<1) :
    ∃ δ>0,∃ c>0,∃ σ>0,∃ C>0,∃ K≥1,
      ∀ (l n m : ℕ),3≤l+1 → 4*(k*k)≤k+n →
      ∀ (d : (F⊕Fin m)≃Site (k+n) (l+1)) (B : Fin (l+1)→M),
      (∀ i,(B i).PosDef) → (∑ i,B i)=1 →
      ∀ (z : F→ℂ) (A : M) (a : ℂ) (ρ θ : ℝ),
      (∀ j,‖z j‖≤1) → ‖a‖^2≤qMax → 0≤ρ → (∀ j,‖z j-a‖≤min δ ρ) → θ≤δ^2 →
      let w : ℝ := ((k+n:ℕ):ℝ)
      let α := (1/3)*ginibreSchurMassCost B A
      let Q := ginibreGramBlockAmplitude B
      let V := ginibreGramBlockComplement B
      let J₀ := ((l+1:ℕ):ℝ)*(w*((k:ℝ)*‖a‖^2+4*(k:ℝ)^5*ρ)+(k:ℝ)*Real.log 2)
      (∫⁻ Y : Fin (l+1)→U in (ginibreAngularFieldFailure θ)ᶜ,
          ‖ginibreRingRadialReplacementError n z A Q V Y‖ₑ
          ∂Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar F)) ≤
        ENNReal.ofReal ((ginibreWishartTiltMass w k n).toReal^(l+1) *
          (C*((l+1:ℕ):ℝ)*K^(l+1))*Real.exp (J₀+4*(k:ℝ)*α-σ*w)) *
          (ENNReal.ofReal ((20*(k:ℝ)^3)^(k*k)*Real.Gamma (((k*k:ℕ):ℝ)/2+1) *
            (2*(c*w))^(-(((k*k:ℕ):ℝ)/2))))^l := by
  obtain ⟨δ,hδ,c,hc,σ,hσ,C,hC,K,hK,H⟩ :=
    exists_lintegral_ginibreRingRadialReplacementError_le hk hqMax₀ hqMax
  refine ⟨δ,hδ,c,hc,σ,hσ,C,hC,K,hK,?_⟩
  intro l n m hL hn d B hB hSum z A a ρ θ hz hq hρ hOff hθ w α Q V J₀
  obtain ⟨u,hu,hRoot⟩ := exists_ginibreGramBlockAmplitude_squareRoots d B hB hSum
  let S (i : Fin (l+1)) := ginibreRingBlockRows Q i
  have hV : Vᴴ*V=1 := ginibreFrameComplement_isometry _ Q
  have h := H l n m hL hn d u Q V S hV hRoot z A a ρ hz hq hρ hOff
  have hCost : schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A=ginibreSchurMassCost B A := by
    rw [← ginibreSchurMassCost_eq_ringSchurCost hL,hu]
  dsimp only at h
  rw [hCost] at h
  rw [← lintegral_indicator (measurableSet_ginibreAngularFieldFailure θ).compl]
  refine (lintegral_mono (fun Y ↦ ?_)).trans h
  by_cases hy : Y∈(ginibreAngularFieldFailure θ)ᶜ
  · have hy' := ginibreAngularFieldFailure_compl_subset_ringAngularChart hδ.le hθ hy
    rw [indicator_of_mem hy,indicator_of_mem hy',ofReal_norm]
  · simp only [indicator_of_notMem hy,zero_le]

end NHBandPoisson
