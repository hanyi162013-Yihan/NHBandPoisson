module

public import NHBandPoisson.KernelTransmissionAngleMix
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Lemma 3.2 for the kernel of the actual Gaussian open chain. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W k n : ℕ}

noncomputable def openEndpointMassRatioPower (p : ℝ) (v : BandVector W (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((blockMass v 0 / blockMass v (Fin.last n))^p)

theorem measurable_openEndpointMassRatioPower (p : ℝ) (hp : 0≤p) :
    Measurable (openEndpointMassRatioPower (W := W) (n := n) p) := by
  unfold openEndpointMassRatioPower
  exact ENNReal.measurable_ofReal.comp ((Real.continuous_rpow_const hp).measurable.comp
    ((continuous_blockMass 0).measurable.div ((continuous_blockMass (Fin.last n)).measurable)))

theorem openEndpointMassRatioPower_smul (p : ℝ) (a : ℂ) (ha : a≠0) (v : BandVector W (n+1)) :
    openEndpointMassRatioPower p (a • v)=openEndpointMassRatioPower p v := by
  unfold openEndpointMassRatioPower
  rw [blockMass_smul,blockMass_smul,mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))]

theorem openEndpointMassRatioPower_unitary (p : ℝ) (U : Fin (n+1) → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b*(U b)ᴴ=1) (v : BandVector W (n+1)) :
    openEndpointMassRatioPower p (diagonalBlockMatrix U *ᵥ v)=openEndpointMassRatioPower p v := by
  have h (b : Fin (n+1)) : (U b)ᴴ*U b=1 := mul_eq_one_comm.mp (hU b)
  unfold openEndpointMassRatioPower
  rw [blockMass_diagonalBlockMatrix_mulVec U h,blockMass_diagonalBlockMatrix_mulVec U h]

theorem openEndpointMassRatioPower_aligned (k : ℕ) (p : ℝ) (y : Fin n → ℝ) :
    openEndpointMassRatioPower p (alignedPathVector k y)=endpointRatioPower p y := by
  have h₀ : openPathPrefixLog y 0=0 := by simp [openPathPrefixLog]
  have hN : openPathPrefixLog y (Fin.last n)=∑ i, y i := by
    simp [openPathPrefixLog]
  have hMass (b : Fin (n+1)) : blockMass (alignedPathVector k y) b =
      Real.exp (openPathPrefixLog y b) := by
    unfold alignedPathVector
    rw [blockMass_alignedVector 0 _ b (pinnedProfileMass_pos_of_log _ _).le,
      pinnedProfileMass_openPathCumulativeLog]
  unfold openEndpointMassRatioPower endpointRatioPower
  rw [hMass 0,hMass (Fin.last n),h₀,hN,Real.exp_zero,one_div,← Real.exp_neg]
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 2
  ring

theorem measurable_kernelActualMixtureDensity (hk : 0<k) (z : ℂ) :
    Measurable (kernelActualMixtureDensity (n := n) k hk z) :=
  (measurable_kernelActualAngleDensity_joint hk z).lintegral_prod_right'

/-- For two or more blocks, the actual pinned kernel line has exponentially
small expected three-quarter power of its near-to-far mass ratio. -/
theorem openKernel_endpointMassRatio_moment_le (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C≥0, ∃ W₀ : ℕ, ∀ k ≥ W₀, ∀ (_hk : 0<k) (z : ℂ) (_hz : ‖z‖^2≤1-δ)
      (m : ℕ), m+1≤(k+1)^2 →
      (∫⁻ A, openEndpointMassRatioPower (3/4)
        (fixedKernelPinnedVector (pathKernelAnchor k (m+1))
          (pinnedKernelFreeCoordinates A z (pathKernelAnchor k (m+1))))
          ∂openMatrixLaw (k+1) (m+2)) ≤
      2*ENNReal.ofReal (Real.exp (C-((m+1 : ℕ) : ℝ)/(16*((k+1 : ℕ) : ℝ)))) := by
  obtain ⟨C,hC,W₀,h⟩ := kernelActualMixtureDensity_endpointMoment_le δ hδ hδ'
  refine ⟨C,hC,W₀,?_⟩
  intro k hk₀ hk z hz m hm
  let n := m+1
  let i := pathKernelAnchor k n
  let G := gaussianProjectiveChartConstant (Fintype.card (DeletedSite i))
  let M := normalizedPathGammaConstant k n * ENNReal.ofReal (kernelReferenceConstant (k+1) n (‖z‖^2))
  let ρ := kernelActualMixtureDensity (n := n) k hk z
  let f (A : BandMatrix (k+1) (n+1)) :=
    openEndpointMassRatioPower (3/4) (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i))
  let T := endpointRatioPower (n := n) (3/4)
  let c := 2*ENNReal.ofReal (Real.exp (C-(n : ℝ)/(16*((k+1 : ℕ) : ℝ))))
  have hρ : Measurable ρ := measurable_kernelActualMixtureDensity (n := n) hk z
  have hT : Measurable T := measurable_endpointRatioPower (3/4)
  have hρT : Measurable (fun y ↦ ρ y*T y) := hρ.mul hT
  have hA := lintegral_openPinnedKernel_D2Mark (n := n) hk z
    (measurable_openEndpointMassRatioPower (3/4) (by norm_num))
    (fun a ha v ↦ openEndpointMassRatioPower_smul _ a ha v)
    (fun U hU v ↦ openEndpointMassRatioPower_unitary _ U hU v)
  simp only [openEndpointMassRatioPower_aligned] at hA
  change G*(∫⁻ A, f A ∂openMatrixLaw (k+1) (n+1)) =
    ∫⁻ y, (M*ρ y)*T y at hA
  simp_rw [mul_assoc] at hA
  rw [lintegral_const_mul M hρT] at hA
  have hNorm := lintegral_openPinnedKernel_D2Mark (n := n) hk z
    (H := fun _ ↦ 1) measurable_const (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  change G*(∫⁻ _A, (1 : ℝ≥0∞) ∂openMatrixLaw (k+1) (n+1)) =
    ∫⁻ y, (M*ρ y)*1 at hNorm
  rw [lintegral_const,measure_univ,mul_one,mul_one] at hNorm
  simp only [mul_one] at hNorm
  rw [lintegral_const_mul _ hρ] at hNorm
  have hMoment : (∫⁻ y, ρ y*T y)≤c*(∫⁻ y, ρ y) := h k hk₀ hk z hz m hm
  have hComp : G*(∫⁻ A, f A ∂openMatrixLaw (k+1) (n+1)) ≤ G*c := by
    rw [hA,hNorm]
    exact (mul_le_mul_of_nonneg_left hMoment zero_le).trans_eq (by ac_rfl)
  have hg₀ : G≠0 := gaussianProjectiveChartConstant_ne_zero _
  have hg₁ : G≠∞ := gaussianProjectiveChartConstant_ne_top _
  have hh := mul_le_mul_of_nonneg_left (a := G⁻¹) hComp zero_le
  rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hg₀ hg₁,one_mul,one_mul] at hh

end NHBandPoisson
