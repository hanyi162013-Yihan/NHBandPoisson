module

public import NHBandPoisson.CrossoverPathTranslation
public import NHBandPoisson.GinibreBandedInverse

/-! The finite regular-chart source exponent in Proposition 19.1.
Replacing the inverses by their matched one-site values gives an
exact cancellation of the scalar spatial potential at every site. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "G" => ComplexUnitary (Fin k)

def crossoverSpatialSiteExponent (D A F : M) (U : G) : ℂ :=
  (U.valᴴ*D*U.val*Dᴴ).trace-(Aᴴ*F*A*F⁻¹).trace

def crossoverSpatialPrelimitExponent (D A F S R V : M) (U : G) : ℂ :=
  (U.valᴴ*R*D*V*Dᴴ).trace-(Aᴴ*F*A*S⁻¹).trace

theorem crossoverSpatialSiteExponent_translate (D A F : M) (U : G)
    (hTrace : A.trace=D.trace) (hF : IsUnit F.det) (a : ℂ) :
    crossoverSpatialSiteExponent (D-a • (1:M)) (A-a • (1:M)) F U=
      crossoverSpatialSiteExponent D A F U := by
  have h := crossoverPathSourceExponent_translate D A hTrace (fun _ ↦ F) (fun _ ↦ U)
    (fun _ _ ↦ hF) (-a)
  simpa [crossoverPathSourceExponent,crossoverSpatialSiteExponent,sub_eq_add_neg] using h

theorem norm_crossoverSpatialPrelimitExponent_sub_site_le (D A F S R V : M) (U : G) :
    ‖crossoverSpatialPrelimitExponent D A F S R V U-crossoverSpatialSiteExponent D A F U‖≤
      (k:ℝ)*(‖U.val‖*‖D‖^2*(‖R-1‖*‖V‖+‖V-U.val‖)+
        ‖A‖^2*‖F‖*‖S⁻¹-F⁻¹‖) := by
  let P := U.valᴴ*(R-1)*D*V*Dᴴ
  let Q := U.valᴴ*D*(V-U.val)*Dᴴ
  let T := Aᴴ*F*A*(S⁻¹-F⁻¹)
  have hEq : crossoverSpatialPrelimitExponent D A F S R V U-
      crossoverSpatialSiteExponent D A F U=P.trace+Q.trace-T.trace := by
    unfold crossoverSpatialPrelimitExponent crossoverSpatialSiteExponent P Q T
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.trace_sub]
    abel
  have hP : ‖P‖≤‖U.val‖*‖R-1‖*‖D‖*‖V‖*‖D‖ := by
    calc
      _ ≤ ‖U.valᴴ*(R-1)*D*V‖*‖Dᴴ‖ := norm_mul_le _ _
      _ ≤ ‖U.valᴴ*(R-1)*D‖*‖V‖*‖Dᴴ‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖U.valᴴ*(R-1)‖*‖D‖*‖V‖*‖Dᴴ‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ _ := by
        rw [Matrix.l2_opNorm_conjTranspose D,← Matrix.l2_opNorm_conjTranspose U.val]
        gcongr
        exact norm_mul_le _ _
  have hQ : ‖Q‖≤‖U.val‖*‖D‖*‖V-U.val‖*‖D‖ := by
    calc
      _ ≤ ‖U.valᴴ*D*(V-U.val)‖*‖Dᴴ‖ := norm_mul_le _ _
      _ ≤ ‖U.valᴴ*D‖*‖V-U.val‖*‖Dᴴ‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ _ := by
        rw [Matrix.l2_opNorm_conjTranspose D,← Matrix.l2_opNorm_conjTranspose U.val]
        gcongr
        exact norm_mul_le _ _
  have hT : ‖T‖≤‖A‖*‖F‖*‖A‖*‖S⁻¹-F⁻¹‖ := by
    calc
      _ ≤ ‖Aᴴ*F*A‖*‖S⁻¹-F⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖Aᴴ*F‖*‖A‖*‖S⁻¹-F⁻¹‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ _ := by
        rw [← Matrix.l2_opNorm_conjTranspose A]
        gcongr
        simpa only [Matrix.l2_opNorm_conjTranspose] using norm_mul_le Aᴴ F
  have hTrace (B : M) : ‖B.trace‖≤(k:ℝ)*‖B‖ := by
    calc
      _ ≤ ∑ i : Fin k, ‖B i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, ‖B‖ := Finset.sum_le_sum fun i _ ↦
        norm_entry_le_ginibreL2OperatorNorm B i i
      _ = _ := by simp [nsmul_eq_mul]
  rw [hEq]
  calc
    _ ≤ (‖P.trace‖+‖Q.trace‖)+‖T.trace‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (k:ℝ)*‖P‖+(k:ℝ)*‖Q‖+(k:ℝ)*‖T‖ :=
      add_le_add (add_le_add (hTrace _) (hTrace _)) (hTrace _)
    _ ≤ (k:ℝ)*(‖U.val‖*‖R-1‖*‖D‖*‖V‖*‖D‖)+
        (k:ℝ)*(‖U.val‖*‖D‖*‖V-U.val‖*‖D‖)+
        (k:ℝ)*(‖A‖*‖F‖*‖A‖*‖S⁻¹-F⁻¹‖) := by gcongr
    _ = _ := by ring

theorem norm_crossoverSpatialPrelimitExponent_sub_site_le_uniform
    (D A F S R V : M) (U : G) {B : ℝ} (hB : 1≤B)
    (hD : ‖D‖≤B) (hA : ‖A‖≤B) (hF : ‖F‖≤B) (hU : ‖U.val‖≤1) (hV : ‖V‖≤B) :
    ‖crossoverSpatialPrelimitExponent D A F S R V U-crossoverSpatialSiteExponent D A F U‖≤
      (k:ℝ)*B^3*(‖R-1‖+‖V-U.val‖+‖S⁻¹-F⁻¹‖) := by
  apply (norm_crossoverSpatialPrelimitExponent_sub_site_le D A F S R V U).trans
  have h₁ : ‖U.val‖*‖D‖^2*‖V‖≤B^3 := by
    calc
      _ ≤ 1*B^2*B := by gcongr
      _ = _ := by ring
  have h₂ : ‖U.val‖*‖D‖^2≤B^3 := by
    calc
      _ ≤ 1*B^2 := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hB)]
  have h₃ : ‖A‖^2*‖F‖≤B^3 := by
    calc
      _ ≤ B^2*B := by gcongr
      _ = _ := by ring
  rw [mul_assoc (k:ℝ) (B^3)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  calc
    _ = (‖U.val‖*‖D‖^2*‖V‖)*‖R-1‖+(‖U.val‖*‖D‖^2)*‖V-U.val‖+
        (‖A‖^2*‖F‖)*‖S⁻¹-F⁻¹‖ := by ring
    _ ≤ B^3*‖R-1‖+B^3*‖V-U.val‖+B^3*‖S⁻¹-F⁻¹‖ := by gcongr
    _ = _ := by ring

theorem norm_crossoverSpatialPrelimitExponent_translate_le
    (D A F S R V : M) (U : G) (a : ℂ) (hTrace : A.trace=D.trace)
    (hF₀ : IsUnit F.det) {B : ℝ} (hB : 1≤B) (hD : ‖D‖≤B) (hA : ‖A‖≤B)
    (hDa : ‖D-a • (1:M)‖≤B) (hAa : ‖A-a • (1:M)‖≤B)
    (hF : ‖F‖≤B) (hU : ‖U.val‖≤1) (hV : ‖V‖≤B) :
    ‖crossoverSpatialPrelimitExponent (D-a • (1:M)) (A-a • (1:M)) F S R V U-
      crossoverSpatialPrelimitExponent D A F S R V U‖≤
      2*(k:ℝ)*B^3*(‖R-1‖+‖V-U.val‖+‖S⁻¹-F⁻¹‖) := by
  let x := crossoverSpatialPrelimitExponent (D-a • (1:M)) (A-a • (1:M)) F S R V U
  let y := crossoverSpatialSiteExponent D A F U
  let z := crossoverSpatialPrelimitExponent D A F S R V U
  have hx := norm_crossoverSpatialPrelimitExponent_sub_site_le_uniform
    (D-a • (1:M)) (A-a • (1:M)) F S R V U hB hDa hAa hF hU hV
  rw [crossoverSpatialSiteExponent_translate D A F U hTrace hF₀ a] at hx
  have hz := norm_crossoverSpatialPrelimitExponent_sub_site_le_uniform
    D A F S R V U hB hD hA hF hU hV
  change ‖x-y‖≤_ at hx
  change ‖z-y‖≤_ at hz
  change ‖x-z‖≤_
  rw [show x-z=(x-y)-(z-y) by ring]
  exact ((norm_sub_le _ _).trans (add_le_add hx hz)).trans_eq (by ring)

/-- The estimate is uniform over arrays of scalar potentials, with no
regularity needed between neighboring sites. -/
theorem norm_sum_crossoverSpatialPrelimitExponent_translate_le
    {I : Type*} [Fintype I] (D A : M) (F S R V : I→M) (U : I→G) (a : I→ℂ)
    (hTrace : A.trace=D.trace) (hF₀ : ∀ i, IsUnit (F i).det)
    {B : ℝ} (hB : 1≤B) (hD : ‖D‖≤B) (hA : ‖A‖≤B)
    (hDa : ∀ i, ‖D-a i • (1:M)‖≤B) (hAa : ∀ i, ‖A-a i • (1:M)‖≤B)
    (hF : ∀ i, ‖F i‖≤B) (hU : ∀ i, ‖(U i).val‖≤1) (hV : ∀ i, ‖V i‖≤B) :
    ‖(∑ i, crossoverSpatialPrelimitExponent (D-a i • (1:M)) (A-a i • (1:M))
        (F i) (S i) (R i) (V i) (U i))-
      (∑ i, crossoverSpatialPrelimitExponent D A (F i) (S i) (R i) (V i) (U i))‖≤
      2*(k:ℝ)*B^3*(∑ i : I, (‖R i-1‖+‖V i-(U i).val‖+‖(S i)⁻¹-(F i)⁻¹‖)) := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact norm_crossoverSpatialPrelimitExponent_translate_le D A (F i) (S i) (R i) (V i)
    (U i) (a i) hTrace (hF₀ i) hB hD hA (hDa i) (hAa i) (hF i) (hU i) (hV i)

end NHBandPoisson
