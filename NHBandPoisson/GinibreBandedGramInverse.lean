module

public import NHBandPoisson.GinibreGramContraction

/-! A banded operator with uniform inverse bounds has an exponentially localized inverse. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

theorem norm_entry_inv_ginibreBanded_le
    {d : I → I → ℕ} (h0 : ∀ i, d i i=0) (hSym : ∀ i j, d i j=d j i)
    (hTri : ∀ i j k, d i k≤d i j+d j k) {r : ℕ} (A : M)
    (hA : IsUnit A.det) (hB : ginibreBandedWithin d r A)
    {N K : ℝ} (hN : 1≤N) (hK : 1≤K) (hNA : ‖A‖≤N) (hAK : ‖A⁻¹‖≤K)
    (i j : I) (k : ℕ) (hCut : ∀ m<k, m*(r+r)+r<d i j) :
    ‖A⁻¹ i j‖≤(1-((N*K)^2)⁻¹)^k*(N*K^2) := by
  let γ := (N^2)⁻¹
  let ρ := 1-((N*K)^2)⁻¹
  let T := (1:M)-γ • (Aᴴ*A)
  let C := (1:M)-T
  let B := γ • Aᴴ
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hρ : ρ<1 := by
    exact sub_lt_self _ (inv_pos.mpr (sq_pos_of_pos (mul_pos hN₀ hK₀)))
  have hT : ‖T‖≤ρ := norm_ginibreGramIteration_le A hA hN hK hNA hAK
  have hρ₀ : 0≤ρ := (norm_nonneg T).trans hT
  have hAdj : ginibreBandedWithin d r Aᴴ := by
    intro x y h
    rw [Matrix.conjTranspose_apply,hB y x (by rwa [← hSym x y]),star_zero]
  have hGram := ginibreBandedWithin_mul hTri hAdj hB
  have hTb : ginibreBandedWithin d (r+r) T := by
    intro x y h
    have hne : x≠y := by
      intro he
      subst y
      rw [h0] at h
      omega
    simp [T,hne,hGram x y h]
  have hBb : ginibreBandedWithin d r B := by
    intro x y h
    change γ • Aᴴ x y = 0
    rw [hAdj x y h,smul_zero]
  have hC : IsUnit C.det := by
    apply (Matrix.isUnit_iff_isUnit_det C).mp
    change IsUnit ((1:M)-T)
    rw [← Units.val_oneSub T (hT.trans_lt hρ)]
    exact (Units.oneSub T (hT.trans_lt hρ)).isUnit
  have hBA : B*A=C := by
    unfold B C T
    rw [Matrix.smul_mul,sub_sub_cancel]
  have hInv : A⁻¹=C⁻¹*B := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc,hBA,Matrix.nonsing_inv_mul _ hC]
  have hBN : ‖B‖≤N⁻¹ := by
    unfold B
    rw [norm_smul,Real.norm_of_nonneg hγ.le,Matrix.l2_opNorm_conjTranspose]
    refine (mul_le_mul_of_nonneg_left hNA hγ.le).trans_eq ?_
    unfold γ
    rw [pow_two,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ hN₀.ne',mul_one]
  rw [hInv]
  have hh := norm_entry_ginibreBandedNeumannInverse_mul_le h0 hTri hTb hBb hρ hT i j k hCut
  refine hh.trans ((mul_le_mul_of_nonneg_left hBN (by positivity)).trans_eq ?_)
  change ρ^k*(1-ρ)⁻¹*N⁻¹=ρ^k*(N*K^2)
  have hScale : (1-ρ)⁻¹*N⁻¹=N*K^2 := by
    unfold ρ
    rw [sub_sub_cancel,inv_inv,mul_pow]
    field_simp
  rw [mul_assoc,hScale]

theorem norm_entry_inv_ginibreBanded_decay
    {d : I → I → ℕ} (h0 : ∀ i, d i i=0) (hSym : ∀ i j, d i j=d j i)
    (hTri : ∀ i j k, d i k≤d i j+d j k) {r : ℕ} (hr : 0<r) (A : M)
    (hA : IsUnit A.det) (hB : ginibreBandedWithin d r A)
    {N K : ℝ} (hN : 1≤N) (hK : 1≤K) (hNA : ‖A‖≤N) (hAK : ‖A⁻¹‖≤K)
    (i j : I) :
    ‖A⁻¹ i j‖≤(1-((N*K)^2)⁻¹)^((d i j-r)/(r+r))*(N*K^2) := by
  apply norm_entry_inv_ginibreBanded_le h0 hSym hTri A hA hB hN hK hNA hAK
  intro m hm
  have h := Nat.div_mul_le_self (d i j-r) (r+r)
  have hh := Nat.mul_lt_mul_of_pos_right hm (show 0<r+r by omega)
  omega

end NHBandPoisson
