module

public import NHBandPoisson.CrossoverRankOneSchurSpecial
public import NHBandPoisson.SchurFlagHaarWishart

/-! Positive scalar Schur block masses determine the normalized
amplitude frame and its zero-sum real log increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {l m k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "I" => J × F
local notation "P" => Fin (1*l)
local notation "R" => Fin 1 ⊕ Fin m

theorem crossoverRankOnePhysicalMass_logMassIncrements (s : J → ℝ)
    (hs : ∀ i, 0<s i) (hSum : (∑ i,s i)=1) (i : J) :
    crossoverRankOnePhysicalMass (logMassIncrements (Real.log ∘ s)) i = ((l+1:ℕ):ℝ)*s i := by
  have h (j : J) : Real.exp (cyclicPrefixValues (logMassIncrements (Real.log ∘ s)) j)=s j/s 0 := by
    rw [cyclicPrefixValues_eq_sum_prefixBonds,sum_prefixBonds_logMassIncrements]
    simp only [Function.comp_apply]
    rw [Real.exp_sub,Real.exp_log (hs j),Real.exp_log (hs _)]
    rfl
  unfold crossoverRankOnePhysicalMass
  simp_rw [h,← Finset.sum_div,hSum]
  have hL : ((l+1:ℕ):ℝ)≠0 := by positivity
  field_simp [(hs 0).ne',hL]

def crossoverRankOneSchurBlockMass (d : R ≃ Site (1+k) (l+1)) (u : ComplexUnitary R) (i : J) : ℝ :=
  (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i 0 0).re

def crossoverRankOneSchurLogIncrements (d : R ≃ Site (1+k) (l+1)) (u : ComplexUnitary R) : J → ℝ :=
  logMassIncrements (Real.log ∘ crossoverRankOneSchurBlockMass d u)

theorem sum_crossoverRankOneSchurBlockMass (d : R ≃ Site (1+k) (l+1)) (u : ComplexUnitary R) :
    (∑ i, crossoverRankOneSchurBlockMass d u i)=1 := by
  have h := congrArg (fun M₀ : M ↦ (M₀ 0 0).re)
    ((sum_schurFlagRingBlockMass d (schurFlagUnitaryColumns u)).trans (schurFlagUnitaryColumns_gram u))
  change ((∑ i, schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i) 0 0).re=((1:M) 0 0).re at h
  rw [Matrix.sum_apply,Matrix.one_apply_eq,Complex.one_re] at h
  change Complex.reCLM (∑ i, schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i 0 0)=1 at h
  rw [map_sum] at h
  exact h

theorem crossoverRankOneSchurBlockMass_pos (d : R ≃ Site (1+k) (l+1)) (u : ComplexUnitary R)
    (hM : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) (i : J) :
    0<crossoverRankOneSchurBlockMass d u i := by
  have h := (hM i).det_pos
  rw [Matrix.det_fin_one] at h
  exact (Complex.pos_iff.mp h).1

theorem crossoverRankOneSchurAmplitude_eq_heights (d : R ≃ Site (1+k) (l+1))
    (u : ComplexUnitary R) (hM : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (V : Matrix I F ℂ) (B : J → M)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, V (i,a) b=B i a b) :
    V=ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights
      (crossoverRankOneSchurHeights (crossoverRankOneSchurLogIncrements d u)) := by
  let s := crossoverRankOneSchurBlockMass d u
  let b := crossoverRankOneSchurLogIncrements d u
  let L := ((l+1:ℕ):ℝ)
  have hs (i : J) : 0<s i := crossoverRankOneSchurBlockMass_pos d u hM i
  have hL : 0<L := by unfold L; positivity
  have hF (i : J) : crossoverRankOnePhysicalMass b i=L*s i :=
    crossoverRankOnePhysicalMass_logMassIncrements s hs (sum_crossoverRankOneSchurBlockMass d u) i
  ext ⟨i,a⟩ j
  have ha : a=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst a
  subst j
  rw [(hB i).2.2 0 0]
  have hB₀ := (hB i).1.det_pos
  rw [Matrix.det_fin_one] at hB₀
  obtain ⟨hRe,hIm⟩ := Complex.pos_iff.mp hB₀
  have hIm₀ : (B i 0 0).im=0 := by simpa only [eq_comm] using hIm
  have hReal : B i 0 0=((B i 0 0).re:ℂ) := by
    apply Complex.ext <;> simp [hIm₀]
  have hSq := congrArg (fun T : M ↦ (T 0 0).re) (hB i).2.1
  simp only [Matrix.mul_apply,Fin.sum_univ_one,Complex.mul_re,hIm₀,zero_mul,sub_zero] at hSq
  change (B i 0 0).re*(B i 0 0).re=s i at hSq
  have hAB : (B i 0 0).re=Real.sqrt (s i) := by
    rw [← hSq,Real.sqrt_mul_self hRe.le]
  simp only [ginibreRingFrameNormalScale,ginibreRingAmplitudeFrameFromHeights,
    Matrix.smul_apply,crossoverRankOneSchurHeights,crossoverRankOneScalarMatrix,Matrix.conjTranspose_apply,
    Matrix.one_apply_eq,smul_eq_mul,mul_one,Complex.star_def,Complex.conj_ofReal]
  rw [hReal,hAB,← Complex.ofReal_mul]
  change (Real.sqrt (s i):ℂ)=((Real.sqrt L)⁻¹*Real.sqrt (crossoverRankOnePhysicalMass b i):ℝ)
  rw [hF,Real.sqrt_mul hL.le,← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hL).ne',one_mul]

theorem crossoverRankOneSchurFromCols_grams (V : Matrix I F ℂ) (U₀ : Matrix I P ℂ)
    (h : (Matrix.fromCols V U₀)ᴴ*Matrix.fromCols V U₀=1) :
    U₀ᴴ*U₀=1 ∧ U₀*U₀ᴴ+V*Vᴴ=1 := by
  let e : I ≃ F⊕P := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let T := Matrix.fromCols V U₀
  let B := T.submatrix id e
  have hB : Bᴴ*B=1 := by
    unfold B
    rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ e id e Function.bijective_id]
    change (Tᴴ*T).submatrix e e=_
    rw [show Tᴴ*T=1 from h,Matrix.submatrix_one_equiv]
  have hRow : B*Bᴴ=1 := Unitary.mul_star_self_of_mem (Matrix.mem_unitaryGroup_iff'.mpr hB)
  have hT : T*Tᴴ=1 := by
    unfold B at hRow
    rwa [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id] at hRow
  constructor
  · rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at h
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ h
  · rw [show T*Tᴴ=Matrix.fromCols V U₀*(Matrix.fromCols V U₀)ᴴ from rfl,
      Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows,add_comm (V*Vᴴ) (U₀*U₀ᴴ)] at hT
    exact hT

end NHBandPoisson
