module

public import NHBandPoisson.ScaledHaarRowFrameGaussianFactor

/-! The inverse-square-root row normalization approaches the identity
in probability. A neighborhood argument handles even singular inputs. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator NNReal ComplexOrder Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem posSemidef_averagedComplexRowGram {W : ℕ} (z : Matrix I (Fin W) ℂ) :
    (averagedComplexRowGram z).PosSemidef := by
  rw [← complexRowGram_inv_sqrt_width_smul]
  exact posSemidef_complexRowGram _

theorem measurable_inverseSqrtComplexRowGramAverage (W : ℕ) :
    Measurable (inverseSqrtComplexRowGramAverage (I := I) (W := W)) := by
  have hC : Continuous (fun z : Matrix I (Fin W) ℂ ↦ CFC.sqrt (averagedComplexRowGram z)) :=
    CFC.continuousOn_sqrt.comp_continuous (continuous_averagedComplexRowGram W)
      (fun z ↦ (posSemidef_averagedComplexRowGram z).nonneg)
  exact measurable_complexMatrixInverse.comp hC.measurable

theorem continuousWithinAt_complex_matrix_inv_sqrt_one :
    ContinuousWithinAt (fun A : Matrix I I ℂ ↦ (CFC.sqrt A)⁻¹)
      (Ici (0 : Matrix I I ℂ)) (1 : Matrix I I ℂ) := by
  have hRoot : CFC.sqrt (1 : Matrix I I ℂ) = 1 := CFC.sqrt_one
  have hS : ContinuousWithinAt (CFC.sqrt : Matrix I I ℂ → Matrix I I ℂ) (Ici 0) 1 :=
    (CFC.continuousOn_sqrt (A := Matrix I I ℂ)) 1 (show (0 : Matrix I I ℂ) ≤ 1 from zero_le_one)
  have hInv : ContinuousAt (Inv.inv : Matrix I I ℂ → Matrix I I ℂ) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one, show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have hInv' : ContinuousAt (Inv.inv : Matrix I I ℂ → Matrix I I ℂ)
      (CFC.sqrt (1 : Matrix I I ℂ)) := by rwa [hRoot]
  exact hInv'.comp_continuousWithinAt hS

set_option maxHeartbeats 650000 in
theorem tendsto_measureReal_inverseSqrtComplexRowGramAverage_outside_nhds
    {V : Set (Matrix I I ℂ)} (hV : V ∈ 𝓝 (1 : Matrix I I ℂ)) :
    Tendsto (fun W : ℕ ↦ (circularGaussianRowArrayLaw I (Fin W) (1 / 2)).real
      {z | inverseSqrtComplexRowGramAverage z ∉ V}) atTop (𝓝 0) := by
  let F (A : Matrix I I ℂ) := (CFC.sqrt A)⁻¹
  have hF : F 1 = 1 := by
    change (CFC.sqrt (1 : Matrix I I ℂ))⁻¹ = 1
    rw [CFC.sqrt_one, inv_one]
  have hC : ContinuousWithinAt F (Ici 0) 1 := continuousWithinAt_complex_matrix_inv_sqrt_one
  have hN : F ⁻¹' V ∈ 𝓝[Ici (0 : Matrix I I ℂ)] 1 :=
    hC (by rwa [hF] : V ∈ 𝓝 (F 1))
  obtain ⟨B, hB, hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
  have hImp (W : ℕ) (z : Matrix I (Fin W) ℂ) (hz : averagedComplexRowGram z ∈ B) :
      inverseSqrtComplexRowGramAverage z ∈ V := by
    have hPos : averagedComplexRowGram z ∈ Ici (0 : Matrix I I ℂ) :=
      (posSemidef_averagedComplexRowGram z).nonneg
    exact hSub ⟨hz, hPos⟩
  have hBound (W : ℕ) : (circularGaussianRowArrayLaw I (Fin W) (1 / 2)).real
      {z | inverseSqrtComplexRowGramAverage z ∉ V} ≤
      (circularGaussianRowArrayLaw I (Fin W) (1 / 2)).real {z | averagedComplexRowGram z ∉ B} :=
    measureReal_mono (fun z hz hzB ↦ hz (hImp W z hzB))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall hBound)
    (tendsto_measureReal_averagedComplexRowGram_outside_nhds hB)

end NHBandPoisson
