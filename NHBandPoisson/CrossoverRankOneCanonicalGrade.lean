module

public import NHBandPoisson.CrossoverRankOneStaircaseNormalBounds
public import NHBandPoisson.CrossoverBorderedGradeBound
public import NHBandPoisson.CrossoverBorderedSourceCovariance
public import NHBandPoisson.GinibreCompressionReindex

/-! The graded determinant bound in the gauged scalar site and edge
coordinates uses the explicit normalized normal columns. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l p : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => J⊕J
local notation "N" => Unit⊕Unit

def crossoverRankOneGaugedCutStaircase (x : Fin l→ℝ) (y : J→ℝ) (z : ℂ) :
    Matrix I I ℂ :=
  let u := crossoverRankOneAngularScalar y
  let L := Matrix.diagonal (Sum.elim (fun _ ↦ 1) u)
  let R := Matrix.diagonal (Sum.elim (star ∘ u) (fun _ ↦ 1))
  L*ginibreResidualOffDiagonal (crossoverRankOneCutStaircase x z)*R

theorem norm_det_submatrix_crossoverRankOneGaugedCutStaircase_le {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin l→ℝ) (y : J→ℝ) (z : ℂ) (r c : α→I) :
    ‖((crossoverRankOneGaugedCutStaircase x y z).submatrix r c).det‖≤
      ‖z‖^(Fintype.card α)*Real.exp (ginibreScalarDiagonalIntervalSupport (Fintype.card α) x) := by
  unfold crossoverRankOneGaugedCutStaircase
  rw [norm_det_submatrix_diagonal_unit_gauge]
  · exact norm_det_submatrix_offDiagonal_crossoverRankOneCutStaircase_le x z r c
  · rintro (i|i) <;> simp [norm_crossoverRankOneAngularScalar]
  · rintro (i|i) <;> simp [norm_crossoverRankOneAngularScalar]

def crossoverRankOneCanonicalSourcePolynomial (b y : J→ℝ) (D K : Matrix I I ℂ) :
    ℂ[X] :=
  let F := crossoverRankOnePhysicalMass b
  let u := crossoverRankOneAngularScalar y
  let v := crossoverRankOnePositiveNormal F
  let w := crossoverRankOneReciprocalNormal F
  let U := crossoverPairedNormalColumns (fun i ↦ u i*v i) (fun i ↦ (w i:ℂ))
  let V := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*w i)
  crossoverBorderedSourcePolynomial D K V Uᴴ

private theorem norm_l2_submatrix_equiv_rect {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (M : Matrix A B ℂ) (e : C≃A) (f : D≃B) :
    ‖M.submatrix e f‖=‖M‖ := by
  have h : ‖M.submatrix e f‖*‖M.submatrix e f‖=‖M‖*‖M‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,ginibreL2OperatorNorm_submatrix_equiv]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using h)

set_option maxHeartbeats 2200000 in
theorem norm_coeff_crossoverRankOneCanonicalSourcePolynomial_le_of_minor_bound
    (x : Fin l→ℝ) (y : J→ℝ) (B D : Matrix I I ℂ) (hD : IsUnit D.det)
    {z : ℝ} (hz : 0≤z)
    (hMinor : ∀ r c : Fin p→I, ‖(B.submatrix r c).det‖≤
      z^p*Real.exp (ginibreScalarDiagonalIntervalSupport p x))
    {K C : ℝ} (hK : 0<K) (hC : 0≤C) (hInv : ‖D⁻¹‖≤K)
    (hRow : ∀ i, (∑ j,‖D⁻¹ i j‖)≤C) (hCol : ∀ j, (∑ i,‖D⁻¹ i j‖)≤C) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
    let t := (2*K)⁻¹
    let M₁ := ginibreScalarDiagonalIntervalSupport 1 x
    let F := 1+16*C*t*Real.exp M₁
    ‖(crossoverRankOneCanonicalSourcePolynomial b y D B).coeff p‖≤
      (2*(3/2)^2*‖D.det‖)*(F^2*Real.exp (ginibreScalarDiagonalIntervalSupport p x))*
        (((4*C)*((l+1:ℕ):ℝ)*z)^p/(p.factorial:ℝ))/t^2 := by
  intro b t M₁ F
  let M := crossoverRankOnePhysicalMass b
  let u := crossoverRankOneAngularScalar y
  let v := crossoverRankOnePositiveNormal M
  let w := crossoverRankOneReciprocalNormal M
  let U := crossoverPairedNormalColumns (fun i ↦ u i*v i) (fun i ↦ (w i:ℂ))
  let V := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*w i)
  let e := (Fintype.equivFin I).symm
  let f : Fin 2≃N := (Fintype.equivFinOfCardEq (by simp : Fintype.card N=2)).symm
  let D₀ := D.submatrix e e
  let B₀ := B.submatrix e e
  let V₀ := V.submatrix e f
  let U₀ := Uᴴ.submatrix f e
  let E := Real.exp (M₁/2)/Real.sqrt ((l+1:ℕ):ℝ)
  let P := z^p*Real.exp (ginibreScalarDiagonalIntervalSupport p x)
  have hE : 0≤E := by unfold E; positivity
  have hP : 0≤P := by unfold P; positivity
  have hM (i : J) : 0<M i := crossoverRankOnePhysicalMass_pos b i
  have hu (i : J) : ‖u i‖=1 := norm_crossoverRankOneAngularScalar y i
  have hv : (∑ i,‖(v i:ℂ)‖^2)=1 :=
    sum_sq_norm_crossoverRankOnePositiveNormal M hM (sum_crossoverRankOnePhysicalMass b)
  have hw : (∑ i,‖(w i:ℂ)‖^2)=1 := sum_sq_norm_crossoverRankOneReciprocalNormal M hM
  have hNormV : ‖V₀‖≤1 := by
    rw [show V₀=V.submatrix e f from rfl,norm_l2_submatrix_equiv_rect]
    refine (norm_crossoverPairedNormalColumns_eq_one _ _ hv ?_).le
    simpa only [norm_mul,hu,one_mul] using hw
  have hNormU : ‖U₀‖≤1 := by
    rw [show U₀=Uᴴ.submatrix f e from rfl,norm_l2_submatrix_equiv_rect,Matrix.l2_opNorm_conjTranspose]
    refine (norm_crossoverPairedNormalColumns_eq_one _ _ ?_ hw).le
    simpa only [norm_mul,hu,one_mul] using hv
  have hve (i : J) : ‖(v i:ℂ)‖≤E := by
    unfold v crossoverRankOnePositiveNormal
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (crossoverRankOnePhysicalNormals_le_exp_support x i).1
  have hwe (i : J) : ‖(w i:ℂ)‖≤E := by
    unfold w crossoverRankOneReciprocalNormal
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (crossoverRankOnePhysicalNormals_le_exp_support x i).2.1
  have hVE (i j) : ‖V₀ i j‖≤E := by
    change ‖V (e i) (f j)‖≤_
    rcases e i with s|s <;> rcases f j with a|a <;>
      simp only [V,crossoverPairedNormalColumns,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply,Matrix.zero_apply,norm_zero,norm_mul,hu,one_mul]
    all_goals first | exact hve _ | exact hwe _ | exact hE
  have hUE (i j) : ‖U₀ i j‖≤E := by
    change ‖star (U (e j) (f i))‖≤_
    rw [norm_star]
    rcases e j with s|s <;> rcases f i with a|a <;>
      simp only [U,crossoverPairedNormalColumns,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply,Matrix.zero_apply,norm_zero,norm_mul,hu,one_mul]
    all_goals first | exact hve _ | exact hwe _ | exact hE
  have hDet : D₀.det=D.det := Matrix.det_submatrix_equiv_self e _
  have hDInv : D₀⁻¹=(D⁻¹).submatrix e e := Matrix.inv_submatrix_equiv D e e
  have hI₀ : ‖D₀⁻¹‖≤K := by rw [hDInv,ginibreL2OperatorNorm_submatrix_equiv]; exact hInv
  have hRow₀ i : (∑ j,‖D₀⁻¹ i j‖)≤C := by
    rw [hDInv]
    exact (e.sum_comp fun j ↦ ‖D⁻¹ (e i) j‖).trans_le (hRow (e i))
  have hCol₀ j : (∑ i,‖D₀⁻¹ i j‖)≤C := by
    rw [hDInv]
    exact (e.sum_comp fun i ↦ ‖D⁻¹ i (e j)‖).trans_le (hCol (e j))
  have hB (r c : Fin p→Fin (Fintype.card I)) : ‖(B₀.submatrix r c).det‖≤P := by
    unfold B₀ P
    rw [Matrix.submatrix_submatrix]
    exact hMinor (e ∘ r) (e ∘ c)
  have h := norm_coeff_crossoverBorderedSourcePolynomial_le_of_frames
    D₀ B₀ V₀ U₀ (hDet.symm ▸ hD) hK hC hE hE hP hI₀ hNormV hNormU
    hRow₀ hCol₀ hVE hUE hB
  have hPoly : crossoverBorderedSourcePolynomial D₀ B₀ V₀ U₀=
      crossoverRankOneCanonicalSourcePolynomial b y D B :=
    crossoverBorderedSourcePolynomial_submatrix D B V Uᴴ e f
  rw [hPoly,hDet] at h
  refine h.trans_eq ?_
  have hCard : Fintype.card I=2*(l+1) := by simp; omega
  have hSquare : E*E=Real.exp M₁/((l+1:ℕ):ℝ) := by
    unfold E
    rw [div_mul_div_comm,← Real.exp_add,show M₁/2+M₁/2=M₁ by ring,
      Real.mul_self_sqrt (by positivity)]
  have hFactor :
      1+2*(2:ℝ)^2*C*(t*E)*E*(Fintype.card I:ℝ)=F := by
    unfold F
    rw [hCard,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ = 1+16*C*t*(E*E)*((l+1:ℕ):ℝ) := by ring
      _ = _ := by rw [hSquare]; field_simp
  change ((↑(Nat.factorial 2)*(3/2)^2)*‖D.det‖)*
    ((2*C)^p*(1+2*(2:ℝ)^2*C*(t*E)*E*(Fintype.card (Fin (Fintype.card I)):ℝ))^2*
      P*((Fintype.card (Fin (Fintype.card I)):ℝ)^p/(p.factorial:ℝ)))/t^2=_
  rw [Fintype.card_fin,hFactor,hCard,Nat.cast_mul,Nat.cast_ofNat]
  unfold P
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.mul_one, Nat.cast_ofNat]
  simp only [mul_pow]
  ring_nf
  rw [show (2:ℝ)^(p*2)=4^p by rw [Nat.mul_comm,pow_mul]; norm_num]

theorem norm_coeff_crossoverRankOneCanonicalSourcePolynomial_le
    (x : Fin l→ℝ) (y : J→ℝ) (z : ℂ) (D : Matrix I I ℂ) (hD : IsUnit D.det)
    {K C : ℝ} (hK : 0<K) (hC : 0≤C) (hInv : ‖D⁻¹‖≤K)
    (hRow : ∀ i, (∑ j,‖D⁻¹ i j‖)≤C) (hCol : ∀ j, (∑ i,‖D⁻¹ i j‖)≤C) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
    let t := (2*K)⁻¹
    let M₁ := ginibreScalarDiagonalIntervalSupport 1 x
    let F := 1+16*C*t*Real.exp M₁
    ‖(crossoverRankOneCanonicalSourcePolynomial b y D (crossoverRankOneGaugedCutStaircase x y z)).coeff p‖≤
      (2*(3/2)^2*‖D.det‖)*(F^2*Real.exp (ginibreScalarDiagonalIntervalSupport p x))*
        (((4*C)*((l+1:ℕ):ℝ)*‖z‖)^p/(p.factorial:ℝ))/t^2 :=
  norm_coeff_crossoverRankOneCanonicalSourcePolynomial_le_of_minor_bound x y
    (crossoverRankOneGaugedCutStaircase x y z) D hD (norm_nonneg _)
    (fun r c ↦ by simpa only [Fintype.card_fin] using
      norm_det_submatrix_crossoverRankOneGaugedCutStaircase_le x y z r c)
    hK hC hInv hRow hCol

end NHBandPoisson
