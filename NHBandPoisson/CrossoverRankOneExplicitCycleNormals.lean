module

public import NHBandPoisson.CrossoverRankOneNormalBorderCalibration

/-! The two normalized columns of the physical cycle use the
square roots of the masses and of the reciprocal masses. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "A" => ((X × Fin l) ⊕ X)

def crossoverRankOneExplicitCycleNormalScale (b : J → ℝ) : Matrix X X ℂ :=
  ((Real.sqrt (crossoverRankOnePhysicalReciprocalJacobian b))⁻¹:ℝ) • (1:Matrix X X ℂ)

theorem crossoverRankOneCycleFrameAdjoint_eq_diagonal (b : J → ℝ) :
    ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b) =
      Matrix.diagonal (fun i : A ↦ (Real.sqrt
        (crossoverRankOnePhysicalMass b ((ginibreCycleModeToRingIndex l X i).1)):ℂ)) := by
  let e := ginibreCycleModeEquiv l X
  have hi : Function.Injective (fun i : A ↦ (e i).2) := fun i j h ↦
    e.injective (Prod.ext (Subsingleton.elim _ _) h)
  ext i j
  change star ((Matrix.blockDiagonal (crossoverRankOnePhysicalFrame b)) (e j) (e i))=_
  by_cases h : i=j
  · subst j
    simp only [Matrix.blockDiagonal_apply,ite_true,crossoverRankOnePhysicalFrame,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,Complex.star_def,Complex.conj_ofReal,
      Matrix.diagonal_apply_eq]
    rfl
  · have he : (e j).2≠(e i).2 := fun he ↦ h (hi he).symm
    rw [Matrix.blockDiagonal_apply,ite_eq_right he,star_zero,Matrix.diagonal_apply_ne _ h]

theorem crossoverRankOneCycleNormalColumns_apply (i : A) (j : X) :
    (ginibreCycleNormalColumns l : Matrix A X ℂ) i j=((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ) := by
  simp only [ginibreCycleNormalColumns,ginibreConstantSiteFrame,Matrix.submatrix_apply,Matrix.of_apply]
  let u := (ginibreCycleModeEquiv l X i).1
  change ((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ) * (1:Matrix X X ℂ) u j=_
  rw [Subsingleton.elim j u,Matrix.one_apply_eq,mul_one]

theorem crossoverRankOnePhysicalCycleNormals_apply (b : J → ℝ) (i : A) (j : X) :
    let H := crossoverRankOnePhysicalFrame b
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let N := crossoverRankOneExplicitCycleNormalScale b
    let t := (ginibreCycleModeToRingIndex l X i).1
    (S*v) i j=(crossoverRankOnePositiveNormal (crossoverRankOnePhysicalMass b) t:ℂ) ∧
      (S⁻¹ᴴ*v*N) i j=(crossoverRankOneReciprocalNormal (crossoverRankOnePhysicalMass b) t:ℂ) := by
  intro H S v N t
  let L := ((l+1:ℕ):ℝ)
  let F := crossoverRankOnePhysicalMass b
  let c := (fun i : A ↦ (Real.sqrt (F ((ginibreCycleModeToRingIndex l X i).1)):ℂ))
  let I := ∑ j, (F j)⁻¹
  have hL : 0<L := Nat.cast_pos.mpr (Nat.succ_pos l)
  have hI : 0<I := Finset.sum_pos (fun j _ ↦ inv_pos.mpr (crossoverRankOnePhysicalMass_pos b j))
    Finset.univ_nonempty
  have hs : S=Matrix.diagonal c := crossoverRankOneCycleFrameAdjoint_eq_diagonal b
  have hv (i : A) (j : X) : v i j=((Real.sqrt L)⁻¹:ℝ) := crossoverRankOneCycleNormalColumns_apply i j
  have hc (i : A) : star (c i)⁻¹=(c i)⁻¹ := by
    unfold c
    rw [star_inv₀]
    simp
  have hN : N=Matrix.diagonal (fun _ : X ↦ (((Real.sqrt (I/L))⁻¹:ℝ):ℂ)) := by
    unfold N crossoverRankOneExplicitCycleNormalScale crossoverRankOnePhysicalReciprocalJacobian
    ext i j
    rw [Subsingleton.elim j i]
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,Matrix.diagonal_apply_eq]
    rfl
  have hc₀ (i : A) : c i≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (crossoverRankOnePhysicalMass_pos b _)).ne'
  have hsInv : S⁻¹=Matrix.diagonal (fun i ↦ (c i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hs,Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hc₀ _),Matrix.diagonal_one]
  constructor
  · rw [hs,Matrix.diagonal_mul,hv]
    unfold crossoverRankOnePositiveNormal
    change (Real.sqrt (F t):ℂ)*((Real.sqrt L)⁻¹:ℝ)=(Real.sqrt (F t/L):ℝ)
    rw [Real.sqrt_div (crossoverRankOnePhysicalMass_pos b t).le,Complex.ofReal_div,div_eq_mul_inv,
      Complex.ofReal_inv]
  · rw [hsInv,Matrix.diagonal_conjTranspose,hN,Matrix.mul_diagonal,Matrix.diagonal_mul,hv]
    change star ((c i)⁻¹)*((Real.sqrt L)⁻¹:ℝ)*((Real.sqrt (I/L))⁻¹:ℝ)=_
    rw [hc]
    unfold crossoverRankOneReciprocalNormal
    change (Real.sqrt (F t):ℂ)⁻¹*((Real.sqrt L)⁻¹:ℝ)*((Real.sqrt (I/L))⁻¹:ℝ)=
      (Real.sqrt ((F t)⁻¹/I):ℝ)
    rw [Real.sqrt_div hI.le,Real.sqrt_div (inv_nonneg.mpr (crossoverRankOnePhysicalMass_pos b t).le),
      Real.sqrt_inv,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_inv,Complex.ofReal_div]
    have hL' : (Real.sqrt L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
    have hI' : (Real.sqrt I:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hI).ne'
    field_simp [hL',hI']
    rw [Complex.ofReal_div,Complex.ofReal_one]

theorem exists_crossoverRankOnePhysicalCycleNormalComplements (b : J → ℝ) :
    let H := crossoverRankOnePhysicalFrame b
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let N := crossoverRankOneExplicitCycleNormalScale b
    ∃ Q Z : Matrix A (X × Fin l) ℂ,
      Matrix.fromCols Q (S*v)∈Matrix.unitaryGroup A ℂ ∧
      Matrix.fromCols Z (S⁻¹ᴴ*v*N)∈Matrix.unitaryGroup A ℂ := by
  intro H S v N
  obtain ⟨Q,_,_,hQ,_⟩ := exists_ginibreCyclePairedNormalFrames l H
    (crossoverRankOnePhysicalFrame_unit b) (sum_crossoverRankOnePhysicalFrame_gram b)
  let R := S⁻¹ᴴ*v*N
  let t (i : A) := (ginibreCycleModeToRingIndex l X i).1
  let z := crossoverRankOneReciprocalNormal (crossoverRankOnePhysicalMass b)
  have hR (i : A) (j : X) : R i j=(z (t i):ℂ) := (crossoverRankOnePhysicalCycleNormals_apply b i j).2
  have ht : Function.Bijective t := by
    let f : J×X ≃ J :=
      { toFun := Prod.fst
        invFun := fun i ↦ (i,(0,0))
        left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl }
    exact ((ginibreCycleModeToRingIndex l X).trans f).bijective
  have hGram : Rᴴ*R=1 := by
    ext i j
    rw [Subsingleton.elim j i,Matrix.mul_apply,Matrix.one_apply_eq]
    simp only [Matrix.conjTranspose_apply,hR,Complex.star_def,Complex.conj_ofReal,
      ← pow_two]
    simp_rw [← Complex.ofReal_pow,← Complex.ofReal_sum]
    rw [← Complex.ofReal_one]
    congr 1
    have hs := sum_sq_norm_crossoverRankOneReciprocalNormal
      (crossoverRankOnePhysicalMass b) (crossoverRankOnePhysicalMass_pos b)
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
    rw [show (∑ i, (z (t i))^2)=(∑ i, (z i)^2) from
      Fintype.sum_equiv (Equiv.ofBijective t ht) _ _ fun _ ↦ rfl]
    exact hs
  obtain ⟨Z,hZ⟩ := exists_ginibreUnitaryColumnComplement R hGram
  exact ⟨Q,Z,hQ,hZ⟩

end NHBandPoisson
