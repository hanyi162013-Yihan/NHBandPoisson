module

public import NHBandPoisson.OpenKernelActionWeight
public import NHBandPoisson.Energy

/-! The Gaussian part of the fixed-parameter kernel density in block masses. -/

@[expose] public section

open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev OpenNeighborBlock (b : Fin ℓ) := {c : Fin ℓ // OpenAdjacent b c}

def openKernelActiveBlockEquiv (r : Site W ℓ) :
    OpenKernelActive r ≃ OpenNeighborBlock r.1 × Fin W where
  toFun j := (⟨j.val.1,j.property⟩,j.val.2)
  invFun p := ⟨(p.1.val,p.2),p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def openKernelNeighborMass (v : BandVector W ℓ) (b : Fin ℓ) : ℝ :=
  ∑ c : OpenNeighborBlock b, blockMass v c.val

theorem blockMass_le_openKernelNeighborMass (v : BandVector W ℓ) (b : Fin ℓ) :
    blockMass v b ≤ openKernelNeighborMass v b := by
  exact Finset.single_le_sum (f := fun c : OpenNeighborBlock b ↦ blockMass v c.val)
    (fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨b,Or.inl rfl⟩ : OpenNeighborBlock b))

theorem coe_openKernelRawVariance_eq_neighborMass (σ : ℝ≥0) (v : BandVector W ℓ)
    (r : Site W ℓ) :
    (gaussianRowActionVariance σ (fun j : OpenKernelActive r ↦ v j.val) : ℝ) =
      (σ : ℝ) * openKernelNeighborMass v r.1 := by
  unfold gaussianRowActionVariance openKernelNeighborMass
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]
  rw [← Finset.mul_sum]
  congr 1
  let e := openKernelActiveBlockEquiv r
  let f (p : OpenNeighborBlock r.1 × Fin W) := ‖v (p.1.val,p.2)‖ ^ 2
  calc
    _ = ∑ p, f p := e.sum_comp f
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem openKernelDensity_row_eq_neighborMass (σ : ℝ≥0) (hσ : 0 < σ)
    (v : BandVector W ℓ) (z : ℂ) (r : Site W ℓ) (hS : 0 < openKernelNeighborMass v r.1) :
    circularGaussianDensity (gaussianRowActionVariance σ (fun j : OpenKernelActive r ↦ v j.val))
      (z * v r) =
      ENNReal.ofReal ((2 * Real.pi * (σ : ℝ))⁻¹ * (openKernelNeighborMass v r.1)⁻¹ *
        Real.exp (-(‖z‖ ^ 2 / (2 * (σ : ℝ))) * (‖v r‖ ^ 2 / openKernelNeighborMass v r.1))) := by
  have hs : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hV : 0 < gaussianRowActionVariance σ (fun j : OpenKernelActive r ↦ v j.val) := by
    apply NNReal.coe_pos.mp
    rw [coe_openKernelRawVariance_eq_neighborMass]
    exact mul_pos hs hS
  rw [circularGaussianDensity_eq_radial hV, coe_openKernelRawVariance_eq_neighborMass, norm_mul, mul_pow]
  congr 1
  have hExp : -(‖z‖ ^ 2 * ‖v r‖ ^ 2) / (2 * ((σ : ℝ) * openKernelNeighborMass v r.1)) =
      -(‖z‖ ^ 2 / (2 * (σ : ℝ))) * (‖v r‖ ^ 2 / openKernelNeighborMass v r.1) := by
    field_simp [hs.ne', hS.ne']
  rw [hExp]
  field_simp [hs.ne', hS.ne', Real.pi_ne_zero]

private theorem sum_deletedSite_eq_sum_sub (i : Site W ℓ) (f : Site W ℓ → ℝ) :
    (∑ j : DeletedSite i, f j.val) = (∑ j, f j) - f i := by
  have he : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by ext j; simp
  have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  rw [he] at hs
  have hf := Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := (· ≠ i)) f
  apply eq_sub_iff_add_eq.mpr
  simpa only [Finset.subtype_univ] using (congrArg (fun x : ℝ ↦ x + f i) hf).trans hs

private theorem prod_deletedSite_mul (i : Site W ℓ) (f : Site W ℓ → ℝ) :
    (∏ j : DeletedSite i, f j.val) * f i = ∏ j, f j := by
  have he : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by ext j; simp
  have hs := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)
  rw [he] at hs
  have hf := Finset.prod_subtype_eq_prod_filter (s := Finset.univ) (p := (· ≠ i)) f
  simpa only [Finset.subtype_univ] using (congrArg (fun x : ℝ ↦ x * f i) hf).trans hs

/-- Block-mass expression for the Gaussian action density, with the
squared action in the omitted direction given explicitly. -/
noncomputable def openKernelBlockActionFormula (z : ℂ) (i : Site W ℓ)
    (v : BandVector W ℓ) (omittedSq : ℝ) : ℝ≥0∞ :=
  let σ : ℝ := ((6 * (W : ℝ≥0))⁻¹ : ℝ≥0)
  let S := openKernelNeighborMass v
  ENNReal.ofReal (((2 * Real.pi * σ)⁻¹)^Fintype.card (DeletedSite i) *
    (S i.1 * ∏ b, (S b)⁻¹^W) *
    Real.exp (-(‖z‖^2/(2*σ)) * ((∑ b, blockMass v b / S b) - omittedSq / S i.1)))

/-- The first density formula of Appendix D for a coordinate omitted
in a given block. The missing row removes one factor of the local
mass from the denominator and its squared coordinate from the exponent. -/
theorem openKernelRawActionDensity_eq_block_formula (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    (v : BandVector W ℓ) (hS : ∀ b, 0 < openKernelNeighborMass v b) :
    let σ : ℝ := ((6 * (W : ℝ≥0))⁻¹ : ℝ≥0)
    let S := openKernelNeighborMass v
    openKernelRawActionDensity z i v =
      ENNReal.ofReal (((2 * Real.pi * σ)⁻¹) ^ Fintype.card (DeletedSite i) *
        (S i.1 * ∏ b, (S b)⁻¹ ^ W) *
        Real.exp (-(‖z‖ ^ 2 / (2 * σ)) *
          ((∑ b, blockMass v b / S b) - ‖v i‖ ^ 2 / S i.1))) := by
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  let S := openKernelNeighborMass v
  let C : ℝ := (2 * Real.pi * (σ : ℝ))⁻¹
  let q : ℝ := ‖z‖ ^ 2 / (2 * (σ : ℝ))
  let f (r : Site W ℓ) := ‖v r‖ ^ 2 / S r.1
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have he (r : DeletedSite i) :
      circularGaussianDensity (gaussianRowActionVariance σ (fun j : OpenKernelActive r.val ↦ v j.val))
        (z * v r.val) = ENNReal.ofReal (C * (S r.val.1)⁻¹ * Real.exp (-q * f r.val)) :=
    openKernelDensity_row_eq_neighborMass σ hσ v z r.val (hS r.val.1)
  have hSum : (∑ r : DeletedSite i, f r.val) = (∑ b, blockMass v b / S b) - ‖v i‖ ^ 2 / S i.1 := by
    rw [sum_deletedSite_eq_sum_sub, Fintype.sum_prod_type]
    change (∑ b, ∑ a : Fin W, ‖v (b,a)‖ ^ 2 / S b) - _ = _
    simp_rw [← Finset.sum_div]
    rfl
  have hProd : (∏ r : DeletedSite i, (S r.val.1)⁻¹) = S i.1 * ∏ b, (S b)⁻¹ ^ W := by
    have h := prod_deletedSite_mul i (fun r ↦ (S r.1)⁻¹)
    rw [Fintype.prod_prod_type] at h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    let P := ∏ r : DeletedSite i, (S r.val.1)⁻¹
    have hi : S i.1 ≠ 0 := (hS i.1).ne'
    calc
      P = (P * (S i.1)⁻¹) * S i.1 := by rw [mul_assoc, inv_mul_cancel₀ hi, mul_one]
      _ = _ := by rw [show P * (S i.1)⁻¹ = _ from h, mul_comm]
  change openKernelRawActionDensity z i v =
    ENNReal.ofReal (C ^ Fintype.card (DeletedSite i) * (S i.1 * ∏ b, (S b)⁻¹ ^ W) *
      Real.exp (-q * ((∑ b, blockMass v b / S b) - ‖v i‖ ^ 2 / S i.1)))
  change (∏ r : DeletedSite i, circularGaussianDensity
    (gaussianRowActionVariance σ (fun j : OpenKernelActive r.val ↦ v j.val)) (z * v r.val)) = _
  simp_rw [he]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ ↦
    mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (hS r.val.1).le)) (Real.exp_pos _).le)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    hProd, ← Real.exp_sum, ← Finset.mul_sum, hSum]

end NHBandPoisson
