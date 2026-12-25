module

public import NHBandPoisson.GinibreConditionalChartRemoval

/-! The block flatness mark of the wide-band QUE numerator fits the
polynomial envelope for the discarded charts. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators ComplexOrder

namespace NHBandPoisson

variable {l n m : ℕ}
local notation "R" => Fin 1⊕Fin m
local notation "J" => Fin (l+1)

def ginibreRankOneBlockMassDev (d : R≃Site (1+n) (l+1)) (u : ComplexUnitary R) : ℝ :=
  ‖fun i : J ↦ ((l+1:ℕ):ℝ)*(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i 0 0).re-1‖

def ginibreRankOneScaledBlockMassMark (d : R≃Site (1+n) (l+1)) (p : ℕ) (u : ComplexUnitary R) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((ginibreRankOneBlockMassDev d u/
    Real.sqrt (((l+1:ℕ):ℝ)/((1+n:ℕ):ℝ)))^p)

theorem ginibreRankOneBlockMassDev_le (d : R≃Site (1+n) (l+1)) (u : ComplexUnitary R) :
    ginibreRankOneBlockMassDev d u≤((l+1:ℕ):ℝ) := by
  let V := schurFlagUnitaryColumns u
  let g (i : J) := (schurFlagRingBlockMass d V i 0 0).re
  let L := ((l+1:ℕ):ℝ)
  have hL : 1≤L := by unfold L; exact_mod_cast Nat.succ_pos l
  have hg (i : J) : 0≤g i := by
    let E := flagActiveRows (schurFlagRingBlockEmbedding d i)
    have hPos : (schurFlagRingBlockMass d V i).PosSemidef :=
      (Matrix.posSemidef_conjTranspose_mul_self E).conjTranspose_mul_mul_same V
    exact (Complex.nonneg_iff.mp hPos.diag_nonneg).1
  have hTotal := sum_schurFlagRingBlockMass d V
  have hGram : Vᴴ*V=1 := schurFlagUnitaryColumns_gram u
  rw [hGram] at hTotal
  have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ ↦ (A 0 0).re) hTotal
  have hSum : ∑ i,g i=1 := by
    simpa only [Matrix.sum_apply,Complex.re_sum,Matrix.one_apply_eq,Complex.one_re,g] using h
  have hUnit (i : J) : g i≤1 := by
    rw [← hSum]
    exact Finset.single_le_sum (fun j _ ↦ hg j) (Finset.mem_univ i)
  change ‖fun i : J ↦ L*g i-1‖≤L
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hL)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have hLo := mul_nonneg (zero_le_one.trans hL) (hg i)
  have hHi := mul_le_mul_of_nonneg_left (hUnit i) (zero_le_one.trans hL)
  exact ⟨by linarith only [hLo,hL],by linarith only [hHi]⟩

theorem ginibreRankOneScaledBlockMassMark_le (d : R≃Site (1+n) (l+1))
    (p : ℕ) (u : ComplexUnitary R) :
    ginibreRankOneScaledBlockMassMark d p u≤
      ENNReal.ofReal ((((1+n:ℕ):ℝ)*((l+1:ℕ):ℝ))^p) := by
  let W := ((1+n:ℕ):ℝ)
  let L := ((l+1:ℕ):ℝ)
  have hW : 1≤W := by
    unfold W
    exact_mod_cast (show (1 : ℕ)≤1+n from Nat.le_add_right 1 n)
  have hL : 1≤L := by unfold L; exact_mod_cast Nat.succ_pos l
  have hL₀ : 0<L := zero_lt_one.trans_le hL
  have hLW : 1≤W*L := by
    calc
      1 = 1*1 := by simp
      _ ≤ W*L := mul_le_mul hW hL zero_le_one (zero_le_one.trans hW)
  have hS : L/Real.sqrt (L/W)=Real.sqrt (W*L) := by
    rw [Real.sqrt_div hL₀.le,div_div_eq_mul_div,mul_comm L (Real.sqrt W),
      mul_div_assoc,Real.div_sqrt,Real.sqrt_mul (zero_le_one.trans hW)]
  have hNonneg : 0≤ginibreRankOneBlockMassDev d u/Real.sqrt (L/W) :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hBound : ginibreRankOneBlockMassDev d u/Real.sqrt (L/W)≤W*L := by
    calc
      _ ≤ L/Real.sqrt (L/W) :=
        div_le_div_of_nonneg_right (ginibreRankOneBlockMassDev_le d u) (Real.sqrt_nonneg _)
      _ = Real.sqrt (W*L) := hS
      _ ≤ W*L := by
        have hPos : 0≤W*L := zero_le_one.trans hLW
        have hSq := Real.sq_sqrt hPos
        have hMul := mul_le_mul_of_nonneg_right hLW hPos
        nlinarith only [hSq,hMul,Real.sqrt_nonneg (W*L),hPos]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hNonneg hBound p)

theorem exists_ginibreRankOneBlockMassTubeError_le_inverse_width
    {δ r θ t : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hr : 0<r)
    (hθ : 0≤θ) (ht : 0≤t) (hExclude : 0<θ ∨ 0<t) (p : ℕ) :
    ∃ η W₀ : ℝ, 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ}, 3≤l+1 → W₀≤((1+n:ℕ):ℝ) →
      ((l+1:ℕ):ℝ)/((1+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin 1⊕Fin m)≃Site (1+n) (l+1))
        (pv : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
        (a : ℂ), ‖a‖^2≤1-δ →
      ginibreSchurHaarMarkedChartError d pv (fun _ ↦ a) (‖a‖^2) θ t
        (ginibreWishartOperatorTubeFailure 1 r) (ginibreRankOneScaledBlockMassMark d p)≤
          ENNReal.ofReal (((1+n:ℕ):ℝ)⁻¹) := by
  obtain ⟨η,W₀,hη,hW₀,H⟩ := exists_ginibreSchurHaarMarkedTubeError_le_inverse_width
    (k:=1) (by decide) hδ hδ₁ (Rmax:=0) le_rfl hr hθ ht hExclude p
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL hW hRatio d pv a hA
  have ha : ‖a‖≤1 := by nlinarith only [hA,hδ,norm_nonneg a]
  exact H hL hW hRatio d pv a (fun _ ↦ a) ha (norm_nonneg a) hA (fun _ ↦ le_rfl)
    (by simp) (by simp) (ginibreRankOneScaledBlockMassMark d p)
    (ae_of_all _ (ginibreRankOneScaledBlockMassMark_le d p))

end NHBandPoisson
