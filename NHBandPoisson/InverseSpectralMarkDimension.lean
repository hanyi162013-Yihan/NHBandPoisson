module

public import NHBandPoisson.PinnedSpectralWeight
public import NHBandPoisson.OneColumnCauchyBinet

/-! The second inverse mark on irregular profiles can be bounded using
only the dimension of the box. -/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem norm_sq_pinnedOverlap_le_blocks (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hR : ∀ b, R b b) (l r : BandVector W ℓ) :
    ‖∑ i, r i*l i‖^2≤(ℓ:ℝ)*‖activePinnedOuterProduct R l r‖^2 := by
  let g (b : Fin ℓ) := ∑ a : Fin W, r (b,a)*l (b,a)
  have hBlock (b : Fin ℓ) : ‖g b‖^2≤
      (∑ a : Fin W, ‖l (b,a)‖^2)*(∑ a : Fin W, ‖r (b,a)‖^2) := by
    have hG : ‖g b‖≤∑ a : Fin W, ‖l (b,a)‖*‖r (b,a)‖ := by
      unfold g
      simpa only [norm_mul,mul_comm] using
        (norm_sum_le Finset.univ (fun a : Fin W ↦ r (b,a)*l (b,a)))
    exact (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun a : Fin W ↦ ‖l (b,a)‖) (fun a : Fin W ↦ ‖r (b,a)‖))
  have hSum : (∑ b, ‖g b‖^2)≤‖activePinnedOuterProduct R l r‖^2 := by
    rw [norm_sq_activePinnedOuterProduct, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun b _ ↦ (hBlock b).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    let e : Fin W ↪ AdjacentRowColumns R (b,a) :=
      ⟨fun j ↦ ⟨(b,j),hR b⟩,fun j k h ↦ congrArg (fun p : AdjacentRowColumns R (b,a) ↦ p.val.2) h⟩
    have he : (∑ j : Fin W, ‖r (b,j)‖^2)=∑ j ∈ Finset.univ.map e, ‖r j.val‖^2 := by rw [Finset.sum_map]; rfl
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  rw [Fintype.sum_prod_type]
  have h := norm_sum_sq_le_card_mul_sum_norm_sq g
  simp only [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _))

theorem inv_boxTotalSpectralMark_le_dimension (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hR : ∀ b, R b b) (A : BandMatrix W ℓ) {z : ℂ}
    (hSep : A.charpoly.Separable) (hz : A.charpoly.IsRoot z) (a : Site W ℓ)
    (hM : ∀ i, (principalMinor (shiftedBandMatrix A z) i).det≠0) :
    (boxTotalSpectralMark R A z)⁻¹≤ENNReal.ofReal (3*(W:ℝ)*ℓ) := by
  let r := pinnedRowCandidate A z a
  let l := pinnedRowCandidate Aᵀ z a
  let B := activePinnedOuterProduct R l r
  have hB : 0<‖B‖ := zero_lt_one.trans_le
    (one_le_norm_activePinnedOuterProduct R l r a (hR _) (pinnedRowCandidate_at_pin ..) (pinnedRowCandidate_at_pin ..))
  rw [inv_boxTotalSpectralMark_eq_normalizedTrace R hW hR A hSep hz a hM]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ‖(normalizeByNorm B).trace‖^2≤_
  rw [normalizeByNorm,Matrix.trace_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_pow,inv_pow,← div_eq_inv_mul]
  apply (div_le_iff₀ (sq_pos_of_pos hB)).mpr
  rw [trace_activePinnedOuterProduct R hR l r]
  exact norm_sq_pinnedOverlap_le_blocks R hR l r

end NHBandPoisson
