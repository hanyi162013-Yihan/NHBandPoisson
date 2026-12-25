module

public import NHBandPoisson.OpenResolventEndpointColumn
public import NHBandPoisson.OpenResolventColumnSymmetry
public import NHBandPoisson.FractionalSum

/-! The short-interval Green function estimate (3.9). -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Squared Frobenius norm with an explicit choice of matrix norm. -/
noncomputable def matrixSquareMass {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : ℝ :=
  ∑ j, ∑ i, ‖A i j‖^2

theorem matrixSquareMass_nonneg {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    0≤matrixSquareMass A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem matrixSquareMass_extractBlock (A : BandMatrix W ℓ) (b c : Fin ℓ) :
    matrixSquareMass (extractBlock A b c) = ∑ j : Fin W, blockMass (A.col (c,j)) b := rfl

theorem lintegral_openResolventBlockSquareMoment_le_sum (z : ℂ) (b c : Fin ℓ) (p : ℝ)
    (hp : 0<p) (hp' : p≤1) :
    (∫⁻ A, ENNReal.ofReal ((matrixSquareMass (extractBlock (shiftedBandMatrix A z)⁻¹ b c))^p)
      ∂openMatrixLaw W ℓ) ≤
    ∑ j : Fin W, ∫⁻ A, ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col (c,j)) b)^p)
      ∂openMatrixLaw W ℓ := by
  let f (j : Fin W) (A : BandMatrix W ℓ) :=
    ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col (c,j)) b)^p)
  have hf (j : Fin W) : Measurable (f j) := measurable_resolventBlockColumnMoment z b (c,j) p
  calc
    _ ≤ ∫⁻ A, ∑ j : Fin W, f j A ∂openMatrixLaw W ℓ := by
      apply lintegral_mono
      intro A
      change ENNReal.ofReal ((matrixSquareMass (extractBlock (shiftedBandMatrix A z)⁻¹ b c))^p) ≤ ∑ j, f j A
      rw [matrixSquareMass_extractBlock]
      let g (j : Fin W) := blockMass ((shiftedBandMatrix A z)⁻¹.col (c,j)) b
      have hg (j : Fin W) : 0≤g j := by
        unfold g blockMass
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hπ := real_finset_sum_rpow_le Finset.univ g (fun j _ ↦ hg j) hp hp'
      change ENNReal.ofReal ((∑ j, g j)^p) ≤ ∑ j, ENNReal.ofReal ((g j)^p)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Real.rpow_nonneg (hg j) _)]
      exact ENNReal.ofReal_le_ofReal hπ
    _ = _ := lintegral_finsetSum _ (fun j _ ↦ hf j)

/-- For paths up to quadratic length, the three-halves Frobenius norm
moment of the endpoint block has exponential length-over-width decay. -/
theorem lintegral_openResolventShortCorner_le (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C≥0, ∃ W₀ : ℕ, ∀ k ≥ W₀, 0<k → ∀ z : ℂ, ‖z‖^2≤1-δ →
      ∀ m : ℕ, m+1≤(k+1)^2 →
      (∫⁻ A, ENNReal.ofReal ((matrixSquareMass
        (extractBlock (shiftedBandMatrix A z)⁻¹ 0 (Fin.last (m+1))))^(3/4 : ℝ))
        ∂openMatrixLaw (k+1) (m+2)) ≤
      ENNReal.ofReal (30*(((k+1 : ℕ) : ℝ)^2)*
        Real.exp (C-((m+1 : ℕ) : ℝ)/(16*((k+1 : ℕ) : ℝ)))) := by
  obtain ⟨C,hC,W₀,h⟩ := openKernel_endpointMassRatio_moment_le δ hδ hδ'
  refine ⟨C,hC,W₀,?_⟩
  intro k hk₀ hk z hz m hm
  let W := k+1
  let n := m+1
  let c := Fin.last n
  let i := pathKernelAnchor k n
  let L := (∫⁻ A, ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col i) 0)^(3/4 : ℝ))
    ∂openMatrixLaw W (n+1))
  let A₀ := ENNReal.ofReal (5*(3*(W : ℝ))^(3/4 : ℝ))
  let B := Real.exp (C-(n : ℝ)/(16*(W : ℝ)))
  have hW : 0<W := by unfold W; omega
  have hW' : (1 : ℝ)≤W := by exact_mod_cast (show 1≤W by omega)
  have hRatio := h k hk₀ hk z hz m hm
  simp only [fixedKernelPinnedVector_eq_pinnedRowCandidate] at hRatio
  have hC₁ := lintegral_openResolventEndpointColumn_le_ratio (n := n) hW z (0 : Fin W)
  have hL : L≤A₀*(2*ENNReal.ofReal B) :=
    hC₁.trans (mul_le_mul_of_nonneg_left hRatio zero_le)
  have hSame (j : Fin W) :
      (∫⁻ A, ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col (c,j)) 0)^(3/4 : ℝ))
        ∂openMatrixLaw W (n+1)) = L := lintegral_openResolventBlockColumnMoment_eq z 0 c j 0 (3/4)
  have hSum : (∑ j : Fin W, ∫⁻ A, ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col (c,j)) 0)^(3/4 : ℝ))
      ∂openMatrixLaw W (n+1)) = (W : ℝ≥0∞)*L := by
    calc
      _ = ∑ _j : Fin W, L := Finset.sum_congr rfl fun j _ ↦ hSame j
      _ = _ := by simp
  change (∫⁻ A, ENNReal.ofReal ((matrixSquareMass (extractBlock (shiftedBandMatrix A z)⁻¹ 0 c))^(3/4 : ℝ))
      ∂openMatrixLaw W (n+1)) ≤ _
  refine (lintegral_openResolventBlockSquareMoment_le_sum z 0 c (3/4) (by norm_num) (by norm_num)).trans ?_
  rw [hSum]
  refine (mul_le_mul_of_nonneg_left hL zero_le).trans ?_
  unfold A₀
  change (W : ℝ≥0∞)* (ENNReal.ofReal (5*(3*(W : ℝ))^(3/4 : ℝ))*(2*ENNReal.ofReal B)) ≤ _
  have hBound : (3*(W : ℝ))^(3/4 : ℝ)≤3*(W : ℝ) := by
    have hr := Real.rpow_le_rpow_of_exponent_le (show 1≤3*(W : ℝ) by linarith only [hW']) (show (3/4 : ℝ)≤1 by norm_num)
    simpa only [Real.rpow_one] using hr
  have hB : 0≤B := Real.exp_nonneg _
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_natCast W,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤2),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ)≤5*(3*(W : ℝ))^(3/4 : ℝ)),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ)≤(W : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  change (W : ℝ)*(5*(3*(W : ℝ))^(3/4 : ℝ)*(2*B)) ≤ 30*(W : ℝ)^2*B
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hBound (by norm_num : (0 : ℝ)≤5))
      (show 0≤2*B by positivity)) (show (0 : ℝ)≤W by positivity)
  exact hx.trans_eq (by ring)

end NHBandPoisson
