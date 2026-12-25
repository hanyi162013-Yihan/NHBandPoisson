module

public import NHBandPoisson.GinibreSchurFrameGaugeCoordinates
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Quantitative bounds in the edge frame with constants independent of the
number of sites. The smallness condition is in operator norm. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace NHBandPoisson

set_option maxHeartbeats 650000

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement
local notation "S" => frameMassThreePointAverage
local notation "V" => frameMassIncrementAverage

private theorem norm_matrix_near_one (A : M) : ‖A‖ ≤ 1+‖A-1‖ := by
  simpa only [norm_one,add_comm] using norm_le_norm_sub_add A (1:M)

private theorem norm_frameMassGram_sub_one_le (U : Mˣ) (h : ‖(U:M)-1‖ ≤ 1) :
    ‖G U-1‖ ≤ 3*‖(U:M)-1‖ := by
  let A : M := U
  have he : A*Aᴴ-1 = (A-1)*Aᴴ+(Aᴴ-1) := by
    rw [Matrix.sub_mul,Matrix.one_mul]
    abel
  change ‖A*Aᴴ-1‖ ≤ _
  rw [he]
  have hAdj : ‖Aᴴ-1‖=‖A-1‖ := by
    have hh : Aᴴ-1 = (A-1)ᴴ := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
    rw [hh]
    exact Matrix.l2_opNorm_conjTranspose (A-1)
  calc
    _ ≤ ‖(A-1)*Aᴴ‖+‖Aᴴ-1‖ := norm_add_le _ _
    _ ≤ ‖A-1‖*2+‖A-1‖ := by
      rw [hAdj]
      refine add_le_add ?_ le_rfl
      apply (norm_mul_le _ _).trans
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_left ((norm_matrix_near_one A).trans (by linarith only [h])) (norm_nonneg _)
    _ = _ := by ring

private theorem norm_near_one_mul (A B : M) (h : ‖A-1‖ ≤ 1) :
    ‖A*B-1‖ ≤ ‖A-1‖+2*‖B-1‖ := by
  have he : A*B-1 = A*(B-1)+(A-1) := by rw [Matrix.mul_sub,Matrix.mul_one]; abel
  rw [he]
  have hA : ‖A‖ ≤ 2 := (norm_matrix_near_one A).trans (by linarith only [h])
  have hB : ‖A*(B-1)‖ ≤ 2*‖B-1‖ := (norm_mul_le A (B-1)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  calc
    _ ≤ ‖A*(B-1)‖+‖A-1‖ := norm_add_le _ _
    _ ≤ 2*‖B-1‖+‖A-1‖ := add_le_add hB le_rfl
    _ = _ := add_comm _ _

omit [Nonempty I] in
private theorem norm_threePointAverage_sub_one (A B : M) :
    ‖(1/3:ℂ) • (A+B+1)-1‖ ≤ (‖A-1‖+‖B-1‖)/3 := by
  have h₁ : (1/3:ℂ) • ((A+B+1)-(1+1+1):M)=(1/3:ℂ) • (A+B+1)-1 := by
    rw [smul_sub,smul_add,smul_add]
    module
  have h₂ : (A+B+1)-(1+1+1) = (A-1)+(B-1) := by abel
  rw [← h₁,h₂,norm_smul,show ‖(1/3:ℂ)‖=(1/3:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq (by ring)

private theorem norm_matrix_inverse_le_two_of_near_one (A : M) (h : ‖A-1‖ ≤ 1/2) :
    ‖A⁻¹‖ ≤ 2 := by
  have h' : ‖(1:M)-A‖ ≤ 1/2 := by rwa [norm_sub_rev]
  have hb := norm_ginibreNeumannInverse_le (1-A) (by norm_num) h'
  rw [sub_sub_cancel] at hb
  exact hb.trans_eq (by norm_num)

omit [Nonempty I] in
private theorem norm_matrix_inverse_sub_inverse_le (A B : M) (hA : IsUnit A) (hB : IsUnit B)
    (hAi : ‖A⁻¹‖ ≤ 2) (hBi : ‖B⁻¹‖ ≤ 2) :
    ‖A⁻¹-B⁻¹‖ ≤ 4*‖A-B‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true hA hB)]
  calc
    _ ≤ (‖A⁻¹‖*‖B-A‖)*‖B⁻¹‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (2*‖B-A‖)*2 := by gcongr
    _ = _ := by rw [norm_sub_rev]; ring

private theorem ginibreSchurFrameGauge_posSemidef_inverse_sub_half {A : M} (hA : A.PosDef)
    (h : ‖A-1‖ ≤ 1/8) : (A⁻¹-(1/2:ℂ) • (1:M)).PosSemidef := by
  have hi := norm_matrix_inverse_le_two_of_near_one A (h.trans (by norm_num))
  let D := A⁻¹-1
  have h1 : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (by simp)
  have hD : ‖D‖ ≤ 1/2 := by
    have hI := norm_matrix_inverse_sub_inverse_le A 1 hA.isUnit isUnit_one hi (by rw [h1,norm_one]; norm_num)
    rw [h1] at hI
    exact hI.trans (by linarith only [h])
  have hSelf : IsSelfAdjoint (-D) := ((hA.isHermitian.inv.sub Matrix.isHermitian_one).isSelfAdjoint).neg
  have hP := Matrix.le_iff.mp (hSelf.le_algebraMap_norm_self)
  rw [norm_neg,Algebra.algebraMap_eq_smul_one,sub_neg_eq_add] at hP
  have hQ : ((1/2-‖D‖:ℝ) • (1:M)).PosSemidef :=
    (show (1:M).PosSemidef from Matrix.PosSemidef.one).smul (sub_nonneg.mpr hD)
  have hEquiv : (1/2-‖D‖:ℝ) • (1:M) + (‖D‖ • (1:M)+D) =
      A⁻¹-(1/2:ℂ) • (1:M) := by
    unfold D
    rw [sub_smul]
    have hhalf : (1/2:ℝ) • (1:M) = (1/2:ℂ) • (1:M) := by
      ext i j
      simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
      push_cast
      rfl
    rw [hhalf]
    module
  exact hEquiv ▸ hQ.add hP

theorem ginibreSchurFrameGauge_gram_difference_bound (e : Equiv.Perm J) (H : J → Mˣ)
    (i : J) {r : ℝ} (hr : r ≤ 1) (h : ‖(g e H i : M)-1‖ ≤ r) :
    ‖(H i:M)⁻¹*(G (H i)-G (H (e i)))*(H i:M)⁻¹ᴴ‖ ≤ 3*r := by
  rw [ginibreSchurFrameGauge_gram_difference,norm_sub_rev]
  exact (norm_frameMassGram_sub_one_le _ (h.trans hr)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))

private theorem ginibreSchurFrameGauge_incrementAverage_near_one
    (e : Equiv.Perm J) (H : J → Mˣ) (i : J) {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1)
    (hPrev : ‖((g e H (e.symm i))⁻¹ : Mˣ).val-1‖ ≤ r)
    (hThis : ‖(g e H i : M)-1‖ ≤ s) :
    ‖V e H i-1‖ ≤ r+s := by
  have hB := (norm_frameMassGram_sub_one_le _ (hPrev.trans hr)).trans
    (mul_le_mul_of_nonneg_left hPrev (by norm_num))
  have hF := (norm_frameMassGram_sub_one_le _ (hThis.trans hs)).trans
    (mul_le_mul_of_nonneg_left hThis (by norm_num))
  have hEq : V e H i=(1/3:ℂ) • (G (g e H (e.symm i))⁻¹+G (g e H i)+1) := by
    unfold frameMassIncrementAverage
    congr 1
    abel
  rw [hEq]
  exact (norm_threePointAverage_sub_one _ _).trans (by linarith only [hB,hF])

theorem ginibreSchurFrameGauge_inverse_bound (e : Equiv.Perm J) (H : J → Mˣ)
    (i : J) {r s : ℝ} (hr : r ≤ 1/20) (hs : s ≤ 1/20)
    (hPrev : ‖((g e H (e.symm i))⁻¹ : Mˣ).val-1‖ ≤ r)
    (hThis : ‖(g e H i : M)-1‖ ≤ s) :
    (((H i:M)ᴴ*(S e (G ∘ H) i)⁻¹*(H i:M)-(1/2:ℂ) • (1:M)).PosSemidef) ∧
      ‖(H i:M)ᴴ*(S e (G ∘ H) i)⁻¹*(H i:M)‖ ≤ 2 := by
  have h := ginibreSchurFrameGauge_incrementAverage_near_one e H i
    (hr.trans (by norm_num)) (hs.trans (by norm_num)) hPrev hThis
  rw [ginibreSchurFrameGauge_inverse]
  exact ⟨ginibreSchurFrameGauge_posSemidef_inverse_sub_half
    (frameMassIncrementAverage_posDef e H i) (h.trans (by linarith only [hr,hs])),
    norm_matrix_inverse_le_two_of_near_one _ (h.trans (by linarith only [hr,hs]))⟩

theorem ginibreSchurFrameGauge_local_bounds (e : Equiv.Perm J) (H : J → Mˣ) (ε : J → ℝ) (i : J)
    (hPrev : ε (e.symm i) ≤ 1/20) (hThis : ε i ≤ 1/20) (hNext : ε (e i) ≤ 1/20)
    (hForward : ‖(g e H i : M)-1‖ ≤ ε i)
    (hForwardNext : ‖(g e H (e i) : M)-1‖ ≤ ε (e i))
    (hBackward : ‖((g e H (e.symm i))⁻¹ : Mˣ).val-1‖ ≤ ε (e.symm i)) :
    let ν := ε (e.symm i)+ε i+ε (e i)
    (((H i:M)ᴴ*(S e (G ∘ H) i)⁻¹*(H i:M)-(1/2:ℂ) • (1:M)).PosSemidef) ∧
    ‖(H i:M)⁻¹*(G (H i)-G (H (e i)))*(H i:M)⁻¹ᴴ‖ ≤ 3*ε i ∧
    ‖(H i:M)ᴴ*((S e (G ∘ H) i)⁻¹-(S e (G ∘ H) (e i))⁻¹)*(H i:M)‖ ≤ 16*ν := by
  intro ν
  let A := V e H i
  let B := ginibreSchurFrameGaugeNext e H i
  have hPrev₀ := (norm_nonneg _).trans hBackward
  have hThis₀ := (norm_nonneg _).trans hForward
  have hNext₀ := (norm_nonneg _).trans hForwardNext
  have hf : ‖G (g e H i)-1‖ ≤ 3*ε i :=
    (norm_frameMassGram_sub_one_le _ (hForward.trans (hThis.trans (by norm_num)))).trans
      (mul_le_mul_of_nonneg_left hForward (by norm_num))
  have hp : ‖((g e H i*g e H (e i):Mˣ):M)-1‖ ≤ ε i+2*ε (e i) := by
    rw [Units.val_mul]
    exact (norm_near_one_mul _ _ (hForward.trans (hThis.trans (by norm_num)))).trans
      (add_le_add hForward (mul_le_mul_of_nonneg_left hForwardNext (by norm_num)))
  have hg : ‖G (g e H i*g e H (e i))-1‖ ≤ 3*(ε i+2*ε (e i)) :=
    (norm_frameMassGram_sub_one_le _ (hp.trans (by linarith only [hThis,hNext]))).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hA : ‖A-1‖ ≤ ε (e.symm i)+ε i := ginibreSchurFrameGauge_incrementAverage_near_one e H i
    (hPrev.trans (by norm_num)) (hThis.trans (by norm_num)) hBackward hForward
  have hB : ‖B-1‖ ≤ 2*ε i+2*ε (e i) := by
    have hEq : B=(1/3:ℂ) • (G (g e H i)+G (g e H i*g e H (e i))+1) := by
      unfold B ginibreSchurFrameGaugeNext
      congr 1
      abel
    rw [hEq]
    exact (norm_threePointAverage_sub_one _ _).trans
      (by linarith only [hf,hg])
  have hA₀ : ‖A-1‖ ≤ 1/2 := hA.trans (by linarith only [hPrev,hThis])
  have hB₀ : ‖B-1‖ ≤ 1/2 := hB.trans (by linarith only [hThis,hNext])
  refine ⟨(ginibreSchurFrameGauge_inverse_bound e H i hPrev hThis hBackward hForward).1,
    ginibreSchurFrameGauge_gram_difference_bound e H i (hThis.trans (by norm_num)) hForward,?_⟩
  rw [ginibreSchurFrameGauge_inverse_difference]
  have hD : ‖A-B‖ ≤ 4*ν := by
    have hh : ‖A-B‖≤‖A-1‖+‖B-1‖ := by
      rw [show A-B=(A-1)-(B-1) by abel]
      exact norm_sub_le _ _
    exact hh.trans (by dsimp [ν]; linarith only [hA,hB,hPrev₀,hThis₀,hNext₀])
  exact (norm_matrix_inverse_sub_inverse_le A B
    (frameMassIncrementAverage_posDef e H i).isUnit (ginibreSchurFrameGaugeNext_posDef e H i).isUnit
    (norm_matrix_inverse_le_two_of_near_one _ hA₀)
    (norm_matrix_inverse_le_two_of_near_one _ hB₀)).trans (by linarith only [hD])

theorem ginibreSchurFrameGauge_bounds (e : Equiv.Perm J) (H : J → Mˣ) (ε : J → ℝ)
    (hε : ∀ i, 0 ≤ ε i) (hSmall : ∀ i, ε i ≤ 1/20)
    (hForward : ∀ i, ‖(g e H i : M)-1‖ ≤ ε i)
    (hBackward : ∀ i, ‖((g e H i)⁻¹ : Mˣ).val-1‖ ≤ ε i)
    (i : J) :
    let ν := ε (e.symm i)+ε i+ε (e i)
    (((H i:M)ᴴ*(S e (G ∘ H) i)⁻¹*(H i:M)-(1/2:ℂ) • (1:M)).PosSemidef) ∧
    ‖(H i:M)⁻¹*(G (H i)-G (H (e i)))*(H i:M)⁻¹ᴴ‖ ≤ 3*ν ∧
    ‖(H i:M)ᴴ*((S e (G ∘ H) i)⁻¹-(S e (G ∘ H) (e i))⁻¹)*(H i:M)‖ ≤ 16*ν := by
  intro ν
  obtain ⟨hEll,hG,hInv⟩ := ginibreSchurFrameGauge_local_bounds e H ε i (hSmall _) (hSmall _) (hSmall _)
    (hForward _) (hForward _) (hBackward _)
  exact ⟨hEll,hG.trans (by dsimp [ν]; linarith only [hε (e.symm i),hε (e i)]),hInv⟩

end NHBandPoisson
