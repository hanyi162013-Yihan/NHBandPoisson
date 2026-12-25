module

public import NHBandPoisson.GinibreRingDeterminantTerms

/-! The spatial linear trace consists of the exact radial trace and
bounded multiples of the summed frame and angular traces. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

private theorem ginibre_trace_sum_adj (T : J → M) :
    (∑ i, ((T i)ᴴ).trace)=star (∑ i, (T i).trace) := by
  simp only [Matrix.trace_conjTranspose]
  change (∑ i, (starRingEnd ℂ) (T i).trace)=(starRingEnd ℂ) (∑ i, (T i).trace)
  exact (map_sum (starRingEnd ℂ) _ _).symm

private theorem norm_trace_ginibre_scalar_matrix_le (a : ℂ) (ha : ‖a‖≤1) :
    ‖((a • (1:M)).trace)‖≤(k:ℝ) := by
  rw [Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin,norm_mul,Complex.norm_natCast]
  exact mul_le_of_le_one_left (Nat.cast_nonneg k) ha

set_option maxHeartbeats 6500000 in
theorem norm_ginibreRingScalarDeterminantLinearTrace_sub_radial_le (a : ℂ)
    (ha : ‖a‖≤1) (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    {K E : ℝ} (hInv : ‖(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹‖≤K) (hE : 0≤E)
    (R R₁ V V₁ : J → M) (A B : J → Block)
    (hLeft : ‖∑ i, (B i).leftMean.trace‖≤E) (hRight : ‖∑ i, (B i).rightMean.trace‖≤E)
    (h11 : ‖∑ i, (B i).topLeft.trace‖≤E) (h12 : ‖∑ i, (B i).topRight.trace‖≤E)
    (h21 : ‖∑ i, (B i).bottomLeft.trace‖≤E) (h22 : ‖∑ i, (B i).bottomRight.trace‖≤E) :
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C := G ⊗ₖ (1:P)
    let G₁ := ∑ j, (T j).linear
    let q := (k:ℂ)*G⁻¹ (.inl 0) (.inl 0)
    ‖(C⁻¹*G₁).trace-q*(∑ i, (R₁ i).trace)‖≤8*K*(k:ℝ)*(E+‖∑ i, (V₁ i).trace‖) := by
  intro T G C G₁ q
  let W := ‖∑ i, (V₁ i).trace‖
  let next := finRotate (l+1)
  have hShift (f : J → ℂ) : (∑ i, f (next i))=∑ i, f i := Equiv.sum_comp next f
  have hLinear (j : Fin 8) :
      ‖(T j.succ).scalar‖≤1 ∧ ‖(T j.succ).flatLeft.trace‖≤(k:ℝ) ∧
        ‖(T j.succ).flatRight.trace‖≤(k:ℝ) ∧
        ‖∑ i, ((T j.succ).linearLeft i).trace‖≤E ∧
        ‖∑ i, ((T j.succ).linearRight i).trace‖≤W := by
    have hOne : ‖(1:M).trace‖≤(k:ℝ) := by simp [Matrix.trace_one]
    have hThird := norm_trace_ginibre_scalar_matrix_le (k:=k) (1/3) (by norm_num [norm_div])
    have hThirdNeg := norm_trace_ginibre_scalar_matrix_le (k:=k) (-1/3) (by norm_num [norm_div])
    have hNinth := norm_trace_ginibre_scalar_matrix_le (k:=k) (1/9) (by norm_num [norm_div])
    have hNinthTwo := norm_trace_ginibre_scalar_matrix_le (k:=k) (2/9) (by norm_num [norm_div])
    have hLeftStar : ‖∑ i, ((B (next i)).leftMeanᴴ).trace‖≤E := by
      rw [ginibre_trace_sum_adj (fun i ↦ (B (next i)).leftMean),norm_star,
        hShift (fun i ↦ (B i).leftMean.trace)]
      exact hLeft
    have hRightStar : ‖∑ i, ((B i).rightMeanᴴ).trace‖≤E := by
      rw [ginibre_trace_sum_adj (fun i ↦ (B i).rightMean),norm_star]
      exact hRight
    have hTopLeft : ‖∑ i, (B (next i)).topLeft.trace‖≤E := by
      rw [hShift (fun i ↦ (B i).topLeft.trace)]
      exact h11
    have hTopRight : ‖∑ i, (B (next i)).topRight.trace‖≤E := by
      rw [hShift (fun i ↦ (B i).topRight.trace)]
      exact h12
    have hZero : ‖∑ _ : J, (0:M).trace‖≤W := by
      simpa only [Matrix.trace_zero,Finset.sum_const_zero,norm_zero] using norm_nonneg (∑ i, (V₁ i).trace)
    have hThirdStar : ‖(((1/3:ℂ) • (1:M))ᴴ).trace‖≤(k:ℝ) := by
      simpa only [Matrix.trace_conjTranspose,norm_star] using hThird
    have hThirdNegStar : ‖(((-1/3:ℂ) • (1:M))ᴴ).trace‖≤(k:ℝ) := by
      simpa only [Matrix.trace_conjTranspose,norm_star] using hThirdNeg
    have haStar : ‖-star a‖≤1 := by simpa only [norm_neg,norm_star] using ha
    have hV : ‖∑ i, (V₁ i).trace‖≤W := le_rfl
    fin_cases j
    · exact ⟨ha,hThird,hOne,hLeft,hZero⟩
    · exact ⟨ha,hThirdNeg,hOne,hRight,hZero⟩
    · exact ⟨haStar,hThirdStar,hOne,hLeftStar,hV⟩
    · exact ⟨haStar,hThirdNegStar,hOne,hRightStar,hZero⟩
    · exact ⟨by change ‖(1:ℂ)‖≤1; simp,hNinthTwo,hOne,hTopLeft,hV⟩
    · exact ⟨by change ‖(1:ℂ)‖≤1; simp,hNinthTwo,hOne,h22,hZero⟩
    · exact ⟨by change ‖(1:ℂ)‖≤1; simp,hNinth,hOne,hTopRight,hV⟩
    · exact ⟨by change ‖(1:ℂ)‖≤1; simp,hNinth,hOne,h21,hZero⟩
  have hTrace (j : Fin 9) := (T j).trace_mul_flatInverse_linear a hA
  have hBase : (C⁻¹*(T 0).linear).trace=q*(∑ i, (R₁ i).trace) := by
    simpa only [T,ginibreRingScalarDeterminantTerms,Matrix.cons_val_zero,ginibreSiteEdgeLabel,
      ↓reduceIte,Matrix.trace_zero,Finset.sum_const_zero,zero_mul,zero_add,mul_one,
      Matrix.trace_one,Fintype.card_fin,q,mul_assoc,mul_left_comm (k:ℂ)] using hTrace 0
  have hTerm (j : Fin 8) : ‖(C⁻¹*(T j.succ).linear).trace‖≤K*(k:ℝ)*(E+W) := by
    rw [hTrace]
    obtain ⟨hb,hf,hg,hl,hr⟩ := hLinear j
    have hK : 0≤K := (norm_nonneg _).trans hInv
    have hG := (norm_entry_le_ginibreL2OperatorNorm G⁻¹
      (ginibreSiteEdgeLabel (T j.succ).colSite (T j.succ).offset)
      (ginibreSiteEdgeLabel (T j.succ).rowSite 0)).trans hInv
    rw [norm_mul,norm_mul]
    calc
      _ ≤ K*1*(E*(k:ℝ)+(k:ℝ)*W) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul]
        gcongr
      _ = _ := by ring
  unfold G₁
  rw [Matrix.mul_sum,Matrix.trace_sum,Fin.sum_univ_succ,hBase,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ ↦ hTerm j)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (8:ℝ)*(K*(k:ℝ)*(E+W))=_
  ring

end NHBandPoisson
