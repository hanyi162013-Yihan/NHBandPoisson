module

public import NHBandPoisson.GrowingDensityTransferPerron
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The frozen distinguished-to-transverse ratio at the root of the
growing-width density calculation and its uniform first derivative. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix

namespace NHBandPoisson

/-- The number of incident edges received by the row in each transition. -/
def growingDensityFrozenPinReceivedEdges (i j : Fin 2) : ℕ :=
  if i=j then 1 else if i=0 then 0 else 2

def growingDensityFrozenPinTransverseWeight (q : ℝ) (s : ℕ) : ℝ :=
  1-(s:ℝ)/3 + (q/(1-q))*(s:ℝ)/3

def growingDensityFrozenPinDistinguishedRatio (q : ℝ) (i j : Fin 2) : ℝ :=
  let s := growingDensityFrozenPinReceivedEdges i j
  (1-(s:ℝ)/3)/((1-q)*growingDensityFrozenPinTransverseWeight q s)

/-- The limiting ratio of the two root sums, minus one. -/
def growingDensityFrozenPinRatioLimit (q : ℝ) : ℝ :=
  let r := growingDensityTransferOffDiagonalRoot q
  (2/3+r/2+r⁻¹/6)/((1-q)*(growingDensityTransferDiagonal q+r))-1

private theorem growingDensityFrozenPinRoot_pos {q : ℝ} (hq : q ∈ Ioo (-1:ℝ) 1) :
    0 < (1+2*(q/(1-q)))/3 := by
  have hd : 1-q ≠ 0 := (sub_pos.mpr hq.2).ne'
  rw [show 1+2*(q/(1-q))=(1+q)/(1-q) by field_simp; ring]
  exact div_pos (div_pos (by linarith [hq.1]) (sub_pos.mpr hq.2)) (by norm_num)

private theorem growingDensityFrozenPinDiagonal_pos {q : ℝ} (hq : q ∈ Ioo (-1:ℝ) 1) :
    0 < growingDensityTransferDiagonal q := by
  have hd : 1-q ≠ 0 := (sub_pos.mpr hq.2).ne'
  unfold growingDensityTransferDiagonal
  rw [show 2+q/(1-q)=(2-q)/(1-q) by field_simp; ring]
  exact div_pos (div_pos (by linarith [hq.2]) (sub_pos.mpr hq.2)) (by norm_num)

theorem growingDensityFrozenPinRatioLimit_eq_pair_expectation {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    let P := growingDensityTransferPerronProjection q
    let T := kernelReferenceTransfer q
    growingDensityFrozenPinRatioLimit q =
      (∑ i, ∑ j, T i j*P j i*growingDensityFrozenPinDistinguishedRatio q i j)/
        (∑ i, ∑ j, T i j*P j i)-1 := by
  intro P T
  let a := growingDensityTransferDiagonal q
  let r := growingDensityTransferOffDiagonalRoot q
  let b := (1-q)/3
  have hq : q ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans_le hq₀,hq₁⟩
  have ha : 0 < a := growingDensityFrozenPinDiagonal_pos hq
  have hr : 0 < r := Real.sqrt_pos.2 (growingDensityFrozenPinRoot_pos hq)
  have hSq : r^2=(1+2*(q/(1-q)))/3 := Real.sq_sqrt (growingDensityFrozenPinRoot_pos hq).le
  have hb : 0 < b := div_pos (sub_pos.mpr hq₁) (by norm_num)
  have hT : T = b • !![a,1;r^2,a] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T,kernelReferenceTransfer, a, b, hSq,growingDensityTransferDiagonal,mul_comm]
  have hRatio (i j : Fin 2) : T i j*growingDensityFrozenPinDistinguishedRatio q i j =
      ((b/(1-q)) • !![(2/3:ℝ),1;1/3,2/3]) i j := by
    have hx : 1-q ≠ 0 := (sub_pos.mpr hq₁).ne'
    rw [hT]
    unfold growingDensityFrozenPinDistinguishedRatio growingDensityFrozenPinTransverseWeight
    fin_cases i <;> fin_cases j <;>
      simp [growingDensityFrozenPinReceivedEdges,hSq,a,growingDensityTransferDiagonal] <;>
      field_simp [hx, show 0 ≠ 2+q/(1-q) by
        have h : 0 ≤ q/(1-q) := div_nonneg hq₀ (sub_pos.mpr hq₁).le
        linarith, show 0 ≠ 1+2*(q/(1-q)) by
        have h : 0 ≤ q/(1-q) := div_nonneg hq₀ (sub_pos.mpr hq₁).le
        linarith] <;> ring
  have hNum : (∑ i, ∑ j, T i j*P j i*growingDensityFrozenPinDistinguishedRatio q i j)=
      b/(1-q)*(2/3+r/2+r⁻¹/6) := by
    have hpoint (i j : Fin 2) : T i j*P j i*growingDensityFrozenPinDistinguishedRatio q i j =
        ((b/(1-q)) • !![(2/3:ℝ),1;1/3,2/3]) i j * P j i := by
      rw [← hRatio]; ring
    simp_rw [hpoint]
    simp [Fin.sum_univ_two,P,growingDensityTransferPerronProjection,← show r = growingDensityTransferOffDiagonalRoot q from rfl]
    ring
  have hDen : (∑ i, ∑ j, T i j*P j i)=b*(a+r) := by
    rw [hT]
    simp [Fin.sum_univ_two,P,growingDensityTransferPerronProjection,← show r = growingDensityTransferOffDiagonalRoot q from rfl]
    field_simp [hr.ne']
    ring
  rw [hNum,hDen]
  change (2/3+r/2+r⁻¹/6)/((1-q)*(a+r))-1 = (b/(1-q)*(2/3+r/2+r⁻¹/6))/(b*(a+r))-1
  congr 1
  field_simp [hb.ne',(sub_pos.mpr hq₁).ne',(add_pos ha hr).ne']

theorem contDiffOn_growingDensityFrozenPinRatioLimit (n : ℕ∞) :
    ContDiffOn ℝ n growingDensityFrozenPinRatioLimit (Ioo (-1:ℝ) 1) := by
  let I := Ioo (-1:ℝ) 1
  have hGap (q : ℝ) (hq : q ∈ I) : 0 < 1-q := sub_pos.mpr hq.2
  have hT : ContDiffOn ℝ n (fun q : ℝ ↦ q/(1-q)) I :=
    contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun q hq ↦ (hGap q hq).ne'
  have hA : ContDiffOn ℝ n growingDensityTransferDiagonal I := by
    unfold growingDensityTransferDiagonal
    exact (contDiffOn_const.add hT).div_const 3
  have hR : ContDiffOn ℝ n growingDensityTransferOffDiagonalRoot I := by
    unfold growingDensityTransferOffDiagonalRoot
    exact ((contDiffOn_const.add (contDiffOn_const.mul hT)).div_const 3).sqrt
      fun q hq ↦ (growingDensityFrozenPinRoot_pos hq).ne'
  have hRp (q : ℝ) (hq : q ∈ I) : 0 < growingDensityTransferOffDiagonalRoot q :=
    Real.sqrt_pos.2 (growingDensityFrozenPinRoot_pos hq)
  have hInv : ContDiffOn ℝ n (fun q ↦ (growingDensityTransferOffDiagonalRoot q)⁻¹) I :=
    hR.inv fun q hq ↦ (hRp q hq).ne'
  unfold growingDensityFrozenPinRatioLimit
  refine ((contDiffOn_const.add (hR.div_const 2) |>.add (hInv.div_const 6)).div
    ((contDiffOn_const.sub contDiffOn_id).mul (hA.add hR)) ?_).sub contDiffOn_const
  exact fun q hq ↦ mul_ne_zero (hGap q hq).ne'
    (add_pos (growingDensityFrozenPinDiagonal_pos hq) (hRp q hq)).ne'

theorem exists_bound_growingDensityFrozenPinRatioLimit_deriv {Q : ℝ} (hQ₁ : Q < 1) :
    ∃ C : ℝ, ∀ q ∈ Icc 0 Q,
      |growingDensityFrozenPinRatioLimit q|+|deriv growingDensityFrozenPinRatioLimit q| ≤ C := by
  have hs : Icc (0:ℝ) Q ⊆ Ioo (-1:ℝ) 1 := fun _ hq ↦
    ⟨neg_one_lt_zero.trans_le hq.1,hq.2.trans_lt hQ₁⟩
  have h := contDiffOn_growingDensityFrozenPinRatioLimit 1
  have hD := h.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image ((h.continuousOn.abs.add hD.abs).mono hs)
  exact ⟨C,fun q hq ↦ hC (mem_image_of_mem _ hq)⟩

end NHBandPoisson
