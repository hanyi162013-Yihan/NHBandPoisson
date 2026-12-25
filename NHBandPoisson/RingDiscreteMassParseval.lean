module

public import NHBandPoisson.RingDiscreteMassFourier

/-! Exact orthogonality of the grid characters and discrete Parseval
for centered block masses, with the same normalization as the profile. -/

@[expose] public noncomputable section

open AddCircle
open scoped ComplexConjugate

namespace NHBandPoisson

theorem fourier_blockCoordinate_generator_eq_one_iff {L : ℕ} [NeZero L]
    (hL : 1 < L) (j : ℤ) :
    fourier j (blockCoordinate (1 : Fin L) : UnitAddCircle) = 1 ↔ (L:ℤ) ∣ j := by
  have hR : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hVal : blockCoordinate (1 : Fin L) = 1/(L:ℝ) := by
    simp [blockCoordinate,Nat.mod_eq_of_lt hL]
  rw [hVal,fourier_apply,← QuotientAddGroup.mk_zsmul]
  change (↑(toCircle (((j • (1/(L:ℝ)) : ℝ)) : UnitAddCircle)) : ℂ) = 1 ↔ (L:ℤ) ∣ j
  have hC (t : UnitAddCircle) : ((↑(toCircle t):ℂ) = 1) ↔ t = 0 := by
    constructor
    · intro ht
      apply AddCircle.injective_toCircle (T := 1) one_ne_zero
      apply Subtype.ext
      simpa only [AddCircle.toCircle_zero,Circle.coe_one] using ht
    · intro ht
      rw [ht,AddCircle.toCircle_zero,Circle.coe_one]
  rw [hC,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul,mul_one,mul_one_div]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q, by exact_mod_cast (eq_div_iff hR).mp hq |>.symm.trans (mul_comm _ _)⟩
  · rintro ⟨q,hq⟩
    refine ⟨q,(eq_div_iff hR).mpr ?_⟩
    rw [mul_comm]
    exact_mod_cast hq.symm

theorem fourier_blockCoordinate_dvd_eq_one {L : ℕ} [NeZero L] {j : ℤ}
    (hj : (L:ℤ) ∣ j) (b : Fin L) :
    fourier j (blockCoordinate b : UnitAddCircle) = 1 := by
  obtain ⟨q,rfl⟩ := hj
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [fourier_apply,← QuotientAddGroup.mk_zsmul]
  have h : ((L:ℤ)*q) • blockCoordinate b = (q*(b.val:ℤ):ℤ) • (1:ℝ) := by
    simp only [zsmul_eq_mul,blockCoordinate,Int.cast_mul,Int.cast_natCast,mul_one]
    field_simp
  rw [h,(AddCircle.coe_eq_zero_iff 1).mpr ⟨_,rfl⟩,AddCircle.toCircle_zero,Circle.coe_one]

private theorem fourier_blockCoordinate_swap {L : ℕ} (a b : Fin L) :
    fourier (a.val:ℤ) (blockCoordinate b : UnitAddCircle) =
      fourier (b.val:ℤ) (blockCoordinate a : UnitAddCircle) := by
  rw [fourier_coe_apply,fourier_coe_apply]
  congr 1
  simp only [blockCoordinate,Int.cast_natCast,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem sum_grid_character_orthogonality {L : ℕ} [NeZero L] (a b : Fin L) :
    (∑ k : Fin L, fourier (-(k.val:ℤ)) (blockCoordinate a : UnitAddCircle) *
        fourier (k.val:ℤ) (blockCoordinate b : UnitAddCircle)) =
      if a=b then (L:ℂ) else 0 := by
  by_cases h : a=b
  · subst b
    simp only [← fourier_add,neg_add_cancel,fourier_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,ite_true]
  · have hL : 1 < L := by
      by_contra hn
      apply h
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      omega
    have hab : (b-a).val ≠ 0 := by
      intro e
      have he : b-a = 0 := Fin.ext (by simpa using e)
      exact h (sub_eq_zero.mp he).symm
    have hd : ¬ (L:ℤ) ∣ (b-a).val := by
      have hb := (b-a).isLt
      intro e
      obtain ⟨q,hq⟩ := e
      have hq₀ : q ≠ 0 := by
        intro e
        simp only [e,mul_zero,Int.natCast_eq_zero] at hq
        exact hab hq
      have hq₁ : 0 < q := by
        have hLp : 0 < (L:ℤ) := by exact_mod_cast NeZero.pos L
        have hbp : 0 < ((b-a).val:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hab
        exact pos_of_mul_pos_right (hq ▸ hbp) hLp.le
      have hge : (L:ℤ) ≤ (L:ℤ)*q := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (by positivity : 0 ≤ (L:ℤ))
      exact (not_le_of_gt (by exact_mod_cast hb : ((b-a).val:ℤ) < L)) (hq ▸ hge)
    have hNon := mt (fourier_blockCoordinate_generator_eq_one_iff hL ((b-a).val:ℤ)).mp hd
    rw [ite_eq_right h,← sum_fourier_blockCoordinate_eq_zero hNon]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = fourier (k.val:ℤ) (blockCoordinate (b-a) : UnitAddCircle) := by
        rw [coe_blockCoordinate_sub,AddCircle.coe_sub]
        simp only [sub_eq_add_neg,fourier_apply,zsmul_add,zsmul_neg,neg_zsmul,toCircle_add,Circle.coe_mul]
        ring
      _ = _ := fourier_blockCoordinate_swap k (b-a)

theorem sum_blockMassVectorFourierCoordinate_mul_conj {L : ℕ} [NeZero L] (x y : Fin L → ℝ) :
    (∑ k : Fin L, blockMassVectorFourierCoordinate (k.val:ℤ) x*
        conj (blockMassVectorFourierCoordinate (k.val:ℤ) y)) =
      ((L:ℂ)⁻¹)*(∑ b, ((x b-1:ℝ):ℂ)*((y b-1:ℝ):ℂ)) := by
  let v (b : Fin L) : ℂ := ((x b-1:ℝ):ℂ)
  let w (b : Fin L) : ℂ := ((y b-1:ℝ):ℂ)
  let C (j : ℤ) (b : Fin L) := fourier j (blockCoordinate b : UnitAddCircle)
  let H (z : Fin L → ℂ) (k : Fin L) : ℂ := ∑ b, C (-(k.val:ℤ)) b*z b
  have hConj (k : Fin L) : conj (H w k) = ∑ b, C (k.val:ℤ) b*w b := by
    simp only [H,map_sum,map_mul,w,Complex.conj_ofReal,C,← fourier_neg,neg_neg]
  have hRaw : (∑ k, H v k*conj (H w k)) = (L:ℂ)*∑ b, v b*w b := by
    calc
      _ = ∑ k : Fin L, ∑ b : Fin L, ∑ c : Fin L,
          (C (-(k.val:ℤ)) b*C (k.val:ℤ) c)*(v b*w c) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hConj]
        dsimp only [H]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = ∑ b : Fin L, ∑ c : Fin L, ∑ k : Fin L,
          (C (-(k.val:ℤ)) b*C (k.val:ℤ) c)*(v b*w c) := by
        rw [Finset.sum_comm]
        congr 1
        funext b
        exact Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_mul,C,sum_grid_character_orthogonality,ite_mul,zero_mul,
          Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum]
  have hCoeff (z : Fin L → ℝ) (k : Fin L) :
      blockMassVectorFourierCoordinate (k.val:ℤ) z =
        (L:ℂ)⁻¹*H (fun b ↦ ((z b-1:ℝ):ℂ)) k := by
    simp only [blockMassVectorFourierCoordinate,H,C,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  calc
    _ = ((L:ℂ)⁻¹)^2 * ∑ k, H v k*conj (H w k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hCoeff,map_mul,map_inv₀,map_natCast]
      change (L:ℂ)⁻¹*H v k * ((L:ℂ)⁻¹*conj (H w k)) = _
      ring
    _ = _ := by
      rw [hRaw]
      have hL : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
      change ((L:ℂ)⁻¹)^2 * ((L:ℂ)*∑ b, v b*w b) = (L:ℂ)⁻¹*∑ b, v b*w b
      field_simp

theorem sum_sq_blockMassVectorFourierCoordinate {L : ℕ} [NeZero L] (x : Fin L → ℝ) :
    (∑ k : Fin L, ‖blockMassVectorFourierCoordinate (k.val:ℤ) x‖^2) =
      ((L:ℝ)⁻¹)*(∑ b, (x b-1)^2) := by
  apply Complex.ofReal_injective
  calc
    _ = ∑ k : Fin L, blockMassVectorFourierCoordinate (k.val:ℤ) x*
        conj (blockMassVectorFourierCoordinate (k.val:ℤ) x) := by
      push_cast only [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Complex.ofReal_pow]
      exact (Complex.mul_conj' _).symm
    _ = ((L:ℂ)⁻¹)*(∑ b, ((x b-1:ℝ):ℂ)*((x b-1:ℝ):ℂ)) :=
      sum_blockMassVectorFourierCoordinate_mul_conj x x
    _ = _ := by
      push_cast
      simp only [pow_two]

end NHBandPoisson
