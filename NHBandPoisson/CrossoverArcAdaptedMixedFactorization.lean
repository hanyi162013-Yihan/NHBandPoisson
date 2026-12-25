module

public import NHBandPoisson.CrossoverArcSpatialProjectedInvariance
public import NHBandPoisson.SchurFlagCoordinateFrameExtension

/-! Once the input and weighted output lines lie in the amplitude
coordinates, their independent complements isolate the ordinary factors. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I O P S : Type*} [Fintype I] [Fintype O] [Fintype P] [Fintype S]
  [DecidableEq I] [DecidableEq O] [DecidableEq P] [DecidableEq S]
local notation "K" => Fin 1
local notation "diagBlocks" => fun A B ↦ Matrix.fromBlocks A 0 0 B

private theorem gram_amplitude_of_fullComplement
    (Q : Matrix I K ℂ) (H : Matrix (I⊕O) (P⊕O) ℂ)
    (h : (Matrix.fromCols (Matrix.fromRows Q (0:Matrix O K ℂ)) H)ᴴ*
      Matrix.fromCols (Matrix.fromRows Q (0:Matrix O K ℂ)) H=1) :
    Qᴴ*Q=1 := by
  ext a b
  have hh := congrFun (congrFun h (Sum.inl a)) (Sum.inl b)
  simpa only [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul_fromCols,Matrix.fromBlocks_apply₁₁,Matrix.one_apply,Sum.inl.injEq,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.conjTranspose_zero,
    Matrix.fromCols_mul_fromRows,Matrix.zero_mul,add_zero] using hh

set_option maxHeartbeats 3400000 in
theorem exists_det_ginibreSpatialProjectedFlagDual_adapted
    (e : K⊕P≃I) (f : I⊕O≃K⊕(P⊕O))
    (Q Q₀ : Matrix I K ℂ) (L₀ H₀ : Matrix (I⊕O) (P⊕O) ℂ)
    (hL₀ : (Matrix.fromCols (Matrix.fromRows Q₀ (0:Matrix O K ℂ)) L₀)ᴴ*
      Matrix.fromCols (Matrix.fromRows Q₀ (0:Matrix O K ℂ)) L₀=1)
    (hH₀ : (Matrix.fromCols (Matrix.fromRows Q (0:Matrix O K ℂ)) H₀)ᴴ*
      Matrix.fromCols (Matrix.fromRows Q (0:Matrix O K ℂ)) H₀=1) :
    ∃ L H : Matrix I P ℂ,
      (Matrix.fromCols Q₀ L)ᴴ*Matrix.fromCols Q₀ L=1 ∧
      (Matrix.fromCols Q H)ᴴ*Matrix.fromCols Q H=1 ∧
      ∀ (E Λ : S→Matrix I I ℂ) (b : O→S) (w : S→O→ℂ)
        (a : S→Matrix K K ℂ) (Z : Matrix I I ℂ) (Zₒ : O→ℂ) (ξ : S × (K × K)→ℂ),
      let E' (i : S) := diagBlocks (E i) (Matrix.diagonal (fun o : O ↦ if b o=i then 1 else 0))
      let Λ' (i : S) := diagBlocks (Λ i) (Matrix.diagonal (w i))
      let Q' := Matrix.fromRows Q (0:Matrix O K ℂ)
      let Z' := diagBlocks Z (Matrix.diagonal Zₒ)
      (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E' Λ' Q' L₀ H₀ a Z')
        (fun _ : K ↦ 0) (fun i ↦ L₀ᴴ*E' i*L₀)
        (fun i ↦ flagComplementCovariance (Λ' i) Q' H₀) ξ).det=
        (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ Q L H a Z)
          (fun _ : K ↦ 0) (fun i ↦ Lᴴ*E i*L)
          (fun i ↦ flagComplementCovariance (Λ i) Q H) ξ).det*
          ∏ o : O,(ginibreOrdinaryCoordinateMatrix (fun _ : K ↦ Zₒ o)
            (fun i ↦ w i o) (b o) ξ).det := by
  obtain ⟨L,hL⟩ := exists_schurFlagAmplitudeComplement e Q₀ (gram_amplitude_of_fullComplement Q₀ L₀ hL₀)
  obtain ⟨H,hH⟩ := exists_schurFlagAmplitudeComplement e Q (gram_amplitude_of_fullComplement Q H₀ hH₀)
  refine ⟨L,H,hL,hH,?_⟩
  intro E Λ b w a Z Zₒ ξ E' Λ' Q' Z'
  let L' : Matrix (I⊕O) (P⊕O) ℂ := schurFlagCoordinateComplement L
  let H' : Matrix (I⊕O) (P⊕O) ℂ := schurFlagCoordinateComplement H
  have hL' : (Matrix.fromCols (Matrix.fromRows Q₀ (0:Matrix O K ℂ)) L')ᴴ*
      Matrix.fromCols (Matrix.fromRows Q₀ (0:Matrix O K ℂ)) L'=1 :=
    schurFlagCoordinateComplement_frameGram Q₀ L hL
  have hH' : (Matrix.fromCols Q' H')ᴴ*Matrix.fromCols Q' H'=1 :=
    schurFlagCoordinateComplement_frameGram Q H hH
  rw [det_ginibreSpatialProjectedFlagDual_changeComplements f E' Λ' Q' _ L' L₀ H' H₀
    hL' hL₀ hH' hH₀ a Z' ξ]
  have h := det_ginibreSpatialProjectedFlagDual_blockOrdinary E Λ b w Q L H a Z Zₒ (fun _ ↦ 0) ξ
  simpa only [zero_add] using h

end NHBandPoisson
