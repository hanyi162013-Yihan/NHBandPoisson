module

public import NHBandPoisson.CrossoverSourcePositivePhysicalQuadratic
public import NHBandPoisson.GinibreClosedFrameIncrementBounds

/-! In the physical cross quadratic, replacing the neighboring
Gram increments by their first Hermitian variations has cubic error. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

private theorem sourcePositiveGramTaylor_bounds (x : X) (hx : ginibreFrameCoordinateSize x ≤ 1/160) :
    let g := ginibreFrameTriangularUnit x
    let Y := hermitianMatrixOfCoordinates x
    let r := ginibreFrameCoordinateSize x
    let A := frameMassGram g - 1
    let B := (g : M)ᴴ * (g : M) - 1
    ‖Y‖ ≤ r ∧ ‖(g : M)-1‖ ≤ 4*r ∧ ‖(g : M)‖ ≤ 2 ∧ ‖(g⁻¹ : Mˣ).val‖ ≤ 2 ∧
    ‖A-Y‖ ≤ 28*r^2 ∧ ‖B-Y‖ ≤ 28*r^2 ∧ ‖A‖ ≤ 5*r ∧ ‖B‖ ≤ 5*r := by
  intro g Y r A B
  have hr : 0 ≤ r := ginibreFrameCoordinateSize_nonneg _
  have hY : ‖Y‖ ≤ r := Real.le_sqrt (norm_nonneg _) (ginibreComplexFrobeniusSq_nonneg _) |>.mpr
    (sq_norm_ginibreL2Operator_le_frobenius _)
  have hSmall : r ≤ 1/8 := hx.trans (by norm_num)
  obtain ⟨hg,hg'⟩ := norm_ginibreFrameTriangular_and_inv_sub_one_le_size x hSmall
  change ‖(g:M)-1‖ ≤ 4*r at hg
  change ‖(g:M)⁻¹-1‖ ≤ 8*r at hg'
  have hG : ‖(g : M)‖ ≤ 2 := by
    have hm := norm_add_le ((g : M)-1) (1:M)
    rw [sub_add_cancel,norm_one] at hm
    have h := hm.trans (add_le_add hg (le_rfl : (1:ℝ) ≤ 1))
    linarith only [h,hSmall]
  have hG' : ‖(g⁻¹ : Mˣ).val‖ ≤ 2 := by
    have hm := norm_add_le ((g : M)⁻¹-1) (1:M)
    rw [sub_add_cancel,norm_one] at hm
    rw [Matrix.coe_units_inv]
    linarith only [hm,hg',hSmall]
  have ha (i : Fin (k+1)) : |x.1 i / 2| ≤ r := by
    have hh := abs_ginibreHermitianTangentComponent_le_size x (.inl i)
    change |x.1 i| ≤ r at hh
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hh,hr]
  obtain ⟨hA,hB⟩ := ginibreFrameTriangular_gram_taylor x hr (hSmall.trans (by norm_num))
    (norm_ginibreFrameShear_le_size x) ha
  have hLinear (Z : M) (hZ : ‖Z-Y‖ ≤ 28*r^2) : ‖Z‖ ≤ 5*r := by
    have hn := norm_add_le (Z-Y) Y
    rw [sub_add_cancel] at hn
    have h := hn.trans (add_le_add hZ hY)
    have hR : r ≤ 1/160 := hx
    nlinarith only [h,mul_nonneg hr (show 0 ≤ 1/160-r by linarith only [hR]),hr]
  exact ⟨hY,hg,hG,hG',hA,hB,hLinear _ hA,hLinear _ hB⟩

set_option maxHeartbeats 6900000 in
theorem norm_crossoverSourcePositiveLocalGramProduct_sub_le (x y z : X)
    (hx : ginibreFrameCoordinateSize x ≤ 1/160)
    (hy : ginibreFrameCoordinateSize y ≤ 1/160)
    (hz : ginibreFrameCoordinateSize z ≤ 1/160) :
    let X₀ := hermitianMatrixOfCoordinates x
    let Y₀ := hermitianMatrixOfCoordinates y
    let Z₀ := hermitianMatrixOfCoordinates z
    let r := ginibreFrameCoordinateSize x + ginibreFrameCoordinateSize y + ginibreFrameCoordinateSize z
    ‖crossoverSourcePositiveLocalGramProduct (ginibreFrameTriangularUnit x) (ginibreFrameTriangularUnit y)
      (ginibreFrameTriangularUnit z) - X₀*(X₀+Y₀+Z₀)‖ ≤ 1300*r^3 := by
  intro X₀ Y₀ Z₀ r
  let a := ginibreFrameTriangularUnit x
  let b := ginibreFrameTriangularUnit y
  let c := ginibreFrameTriangularUnit z
  let s := ginibreFrameCoordinateSize x
  let t := ginibreFrameCoordinateSize y
  let u := ginibreFrameCoordinateSize z
  have hs : 0 ≤ s := ginibreFrameCoordinateSize_nonneg _
  have ht : 0 ≤ t := ginibreFrameCoordinateSize_nonneg _
  have hu : 0 ≤ u := ginibreFrameCoordinateSize_nonneg _
  have hr : r = s+t+u := rfl
  have hs' : s ≤ r := by rw [hr]; linarith only [ht,hu]
  have ht' : t ≤ r := by rw [hr]; linarith only [hs,hu]
  have hu' : u ≤ r := by rw [hr]; linarith only [hs,ht]
  have hr₀ := hs.trans hs'
  obtain ⟨hX,haΔ,ha,_,hAΔ,_,hA,_⟩ := sourcePositiveGramTaylor_bounds x hx
  obtain ⟨hY,_,_,_,hBΔ,_,hB,_⟩ := sourcePositiveGramTaylor_bounds y hy
  obtain ⟨hZ,_,_,hc,_,hCΔ,_,hC⟩ := sourcePositiveGramTaylor_bounds z hz
  let A := frameMassGram a - 1
  let B := frameMassGram b - 1
  let C := (c : M)ᴴ * (c : M) - 1
  let D := frameMassGram c⁻¹
  have hD : ‖D‖ ≤ 4 := by
    unfold D frameMassGram
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_mul hc hc (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hDinv : ((1:M)+C)*D = 1 := by
    have hc₀ : IsUnit (c : M).det := (Matrix.isUnit_iff_isUnit_det _).mp c.isUnit
    have hc₁ : IsUnit ((c : M)ᴴ).det := by rw [Matrix.det_conjTranspose]; exact hc₀.star
    unfold C D frameMassGram
    rw [show (1:M)+((c:M)ᴴ*(c:M)-1) = (c:M)ᴴ*(c:M) by abel,
      Matrix.coe_units_inv,← Matrix.mul_assoc, Matrix.mul_assoc ((c:M)ᴴ),
      Matrix.mul_nonsing_inv _ hc₀,Matrix.mul_one,Matrix.conjTranspose_nonsing_inv,Matrix.mul_nonsing_inv _ hc₁]
  have hCeq : (1-D : M) = C*D := by
    rw [Matrix.add_mul,Matrix.one_mul] at hDinv
    rw [← hDinv]
    abel
  have hBack : ‖((1-D)-Z₀ : M)‖ ≤ 128*u^2 := by
    have hErr : ‖((1-D)-C : M)‖ ≤ 100*u^2 := by
      have he : ((1-D)-C : M) = -(C*(1-D)) := by
        conv_lhs => rw [hCeq]
        noncomm_ring
      rw [he,norm_neg,hCeq]
      have h := (norm_mul_le C (C*D)).trans (mul_le_mul_of_nonneg_left (norm_mul_le C D) (norm_nonneg _))
      refine h.trans ?_
      calc
        _ ≤ (5*u)*((5*u)*4) := by gcongr
        _ = _ := by ring
    have he : ((1-D)-Z₀ : M) = ((1-D)-C)+(C-Z₀) := by abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hErr hCΔ).trans_eq (by ring))
  have hFwd : ‖(a:M)*B*(a:M)ᴴ-Y₀‖ ≤ 88*r^2 := by
    have he : (a:M)*B*(a:M)ᴴ-Y₀ = ((a:M)-1)*B*(a:M)ᴴ + B*((a:M)ᴴ-1) + (B-Y₀) := by noncomm_ring
    have hA₁ : ‖(a:M)ᴴ-1‖ ≤ 4*s := by
      rw [← Matrix.conjTranspose_one,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
      exact haΔ
    have hA₂ : ‖(a:M)ᴴ‖ ≤ 2 := by rw [Matrix.l2_opNorm_conjTranspose]; exact ha
    have hFirst : ‖((a:M)-1)*B*(a:M)ᴴ‖ ≤ (4*s)*(5*t)*2 :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (by gcongr)) hA₂ (norm_nonneg _) (by positivity))
    have hSecond : ‖B*((a:M)ᴴ-1)‖ ≤ (5*t)*(4*s) := (norm_mul_le _ _).trans (by gcongr)
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hFirst hSecond)) hBΔ).trans ?_)
    have hst : s*t ≤ r*r := mul_le_mul hs' ht' ht hr₀
    have hts : t^2 ≤ r^2 := pow_le_pow_left₀ ht ht' 2
    nlinarith only [hst,hts]
  let T := A+(a:M)*B*(a:M)ᴴ+(1-D)
  let T₀ := X₀+Y₀+Z₀
  have hT₀ : ‖T₀‖ ≤ r := (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hX hY)) hZ).trans_eq hr.symm)
  have hT : ‖T-T₀‖ ≤ 244*r^2 := by
    have he : T-T₀ = (A-X₀)+((a:M)*B*(a:M)ᴴ-Y₀)+((1-D)-Z₀) := by unfold T T₀; abel
    have h₁ := hAΔ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs' 2) (by norm_num : 0 ≤ (28:ℝ)))
    have h₂ := hBack.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu' 2) (by norm_num : 0 ≤ (128:ℝ)))
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ hFwd)) h₂).trans_eq (by ring))
  change ‖A*T-X₀*T₀‖ ≤ _
  rw [show A*T-X₀*T₀ = A*(T-T₀)+(A-X₀)*T₀ by noncomm_ring]
  have hA' : ‖A‖ ≤ 5*r := hA.trans (mul_le_mul_of_nonneg_left hs' (by norm_num))
  have hAΔ' : ‖A-X₀‖ ≤ 28*r^2 := hAΔ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs' 2) (by norm_num))
  have hLeft : ‖A*(T-T₀)‖ ≤ (5*r)*(244*r^2) := (norm_mul_le _ _).trans (by gcongr)
  have hRight : ‖(A-X₀)*T₀‖ ≤ (28*r^2)*r := (norm_mul_le _ _).trans (by gcongr)
  exact (norm_add_le _ _).trans ((add_le_add hLeft hRight).trans (by nlinarith only [pow_nonneg hr₀ 3]))

end NHBandPoisson
