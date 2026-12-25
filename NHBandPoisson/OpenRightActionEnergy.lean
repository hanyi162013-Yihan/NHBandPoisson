module

public import NHBandPoisson.OpenProjectiveKacRice
public import NHBandPoisson.OpenKernelPathPotential
public import NHBandPoisson.OpenKernelBlockDensity

/-! The full action density for the ordinary path, in its unadjusted
log-mass increments. -/

@[expose] public section

open scoped ENNReal NNReal

namespace NHBandPoisson

variable {W n ℓ : ℕ}

noncomputable def openFullRawActionDensity (z : ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∏ r : Site W ℓ, circularGaussianDensity
    (gaussianRowActionVariance ((6*(W:ℝ≥0))⁻¹) (fun j : OpenKernelActive r ↦ v j.val))
    (z*v r)

theorem openProjectiveActionWeight_eq_fullRaw (hW : 0<W) (z : ℂ)
    (v : BandVector W ℓ) (hv : ∀ r, v r≠0) :
    openProjectiveActionWeight v z=openFullRawActionDensity z v := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  have hσ : 0<σ := by dsimp [σ]; positivity
  unfold openProjectiveActionWeight openFullRawActionDensity
  rw [← Finset.prod_inv_distrib,ENNReal.ofReal_prod_of_nonneg
    (fun r _ ↦ inv_nonneg.mpr (sq_nonneg ‖v r‖)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [mul_comm,mul_comm z]
  exact circularGaussianDensity_normalized_row hσ (fun j : OpenKernelActive r ↦ v j.val)
    ⟨openKernelDiagonalLabel r,hv r⟩ (hv r) z

noncomputable def openFullActionConstant (W ℓ : ℕ) (z : ℂ) : ℝ :=
  let σ : ℝ := (((6*(W:ℝ≥0))⁻¹:ℝ≥0):ℝ)
  ((2*Real.pi*σ)⁻¹)^(W*ℓ)*(3:ℝ)⁻¹^(W*ℓ)*
    Real.exp (-(W:ℝ)*((ℓ:ℝ)*‖z‖^2))

theorem openFullActionConstant_pos (hW : 0<W) (ℓ : ℕ) (z : ℂ) :
    0<openFullActionConstant W ℓ z := by
  unfold openFullActionConstant
  positivity

theorem openFullRawActionDensity_eq_gibbs (hW : 0<W) (z : ℂ) (v : BandVector W (n+1))
    (hμ : ∀ b, 0<blockMass v b) :
    openFullRawActionDensity z v = ENNReal.ofReal (openFullActionConstant W (n+1) z*
      (∏ b, (blockMass v b)⁻¹^W)*
      Real.exp (-(W:ℝ)*openPathPotential (fun _ ↦ ‖z‖^2) (pathLogMassIncrements (blockMass v)))) := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let q := ‖z‖^2
  let μ := blockMass v
  let S := openKernelNeighborMass v
  let C := (2*Real.pi*(σ:ℝ))⁻¹
  have hσ : 0<σ := by unfold σ; positivity
  have hS (b : Fin (n+1)) : 0<S b := (hμ b).trans_le (blockMass_le_openKernelNeighborMass v b)
  have hC : 0≤C := by unfold C; positivity
  have hW' : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
  have hq : ‖z‖^2/(2*(σ:ℝ))=3*(W:ℝ)*q := by
    dsimp only [σ,q]
    rw [NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_natCast]
    norm_num
    field_simp [hW']
    ring
  have hRow (r : Site W (n+1)) :
      circularGaussianDensity (gaussianRowActionVariance σ (fun j : OpenKernelActive r ↦ v j.val))
        (z*v r)=ENNReal.ofReal (C*(S r.1)⁻¹*
          Real.exp (-(3*(W:ℝ)*q)*(‖v r‖^2/S r.1))) := by
    rw [openKernelDensity_row_eq_neighborMass σ hσ v z r (hS r.1),hq]
  have hSum : (∑ r : Site W (n+1), ‖v r‖^2/S r.1)=∑ b, μ b/S b := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div,μ,blockMass]
  have hProd : (∏ r : Site W (n+1), (S r.1)⁻¹)=∏ b, (S b)⁻¹^W := by
    rw [Fintype.prod_prod_type]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hExp :
      (∏ r : Site W (n+1), Real.exp (-(3*(W:ℝ)*q)*(‖v r‖^2/S r.1)))=
        ∏ b, Real.exp (-(3*(W:ℝ))*(q*(μ b/S b))) := by
    rw [← Real.exp_sum,← Real.exp_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,hSum]
    congr 1
    ring
  have hEnergy : (∑ b, ratioEnergy q (S b/μ b))=
      openPathPotential (fun _ ↦ q) (pathLogMassIncrements μ) := by
    unfold openPathPotential
    exact Finset.sum_congr rfl fun b _ ↦ congrArg (ratioEnergy q)
      (openKernelNeighborMass_div_eq_openPathVertexRatio v hμ b)
  change (∏ r : Site W (n+1), circularGaussianDensity
      (gaussianRowActionVariance σ (fun j : OpenKernelActive r ↦ v j.val)) (z*v r))=_
  simp_rw [hRow]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ ↦
    mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (hS r.1).le)) (Real.exp_nonneg _))]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,card_site,hProd,hExp]
  rw [mul_assoc,← Finset.prod_mul_distrib]
  simp_rw [kernelLocalEnergyFactor W q (μ _) (S _) (hμ _) (hS _)]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← pow_mul,← Real.exp_sum,← Finset.mul_sum,hEnergy]
  change _=C^(W*(n+1))*(3:ℝ)⁻¹^(W*(n+1))*Real.exp (-(W:ℝ)*((n+1:ℕ)*q))*
    (∏ b, (μ b)⁻¹^W)*Real.exp (-(W:ℝ)*openPathPotential (fun _ ↦ q) (pathLogMassIncrements μ))
  have hExpConst : Real.exp (-(W:ℝ)*q)^(n+1)=Real.exp (-(W:ℝ)*((n+1:ℕ)*q)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hExpConst]
  ring

end NHBandPoisson
