module

public import NHBandPoisson.CrossoverArcSpatialStaircaseMinors
public import NHBandPoisson.CrossoverArcPhysicalChartEnvelope

/-! The spatial arc mark and local pin kernel preserve the factorial
source grade bound of the centered weighted companion determinant. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l p : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => J⊕J
local notation "N" => Unit⊕Unit
local notation "A" => Matrix I I ℂ

def crossoverArcCenteredCompanionSourcePolynomial (b y : J→ℝ) (g : J→ℂ) (D : A)
    (Z : Matrix J J ℂ) : ℂ[X] :=
  let G := crossoverArcCanonicalWeightedBorder b y g D Z
  crossoverBorderedSourcePolynomial D (crossoverArcGaugedSource y Z) G.toBlocks₁₂ G.toBlocks₂₁

theorem eval_one_crossoverArcCenteredCompanionSourcePolynomial
    (b y : J→ℝ) (g : J→ℂ) (D : A) (Z : Matrix J J ℂ) :
    (crossoverArcCenteredCompanionSourcePolynomial b y g D Z).eval 1=
      (crossoverArcCanonicalWeightedBorder b y g D Z).det := by
  unfold crossoverArcCenteredCompanionSourcePolynomial
  rw [eval_crossoverBorderedSourcePolynomial]
  simp only [one_smul,crossoverArcCanonicalWeightedBorder,Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,crossoverArcGaugedSource_eq_diagonal_action]

private theorem arc_rectangularNorm_reindex {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (M : Matrix α β ℂ) (e : α'≃α) (f : β'≃β) :
    ‖M.submatrix e f‖=‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,ginibreL2OperatorNorm_submatrix_equiv]

set_option maxHeartbeats 5700000 in
theorem norm_coeff_crossoverArcCenteredCompanionSourcePolynomial_le
    (hl : 3≤l+1) (x : Fin l→ℝ) (y : J→ℝ) (g a s : J→ℂ) (D : A) (hD : IsUnit D.det)
    (hg : ∀ i,‖g i‖≤1) {B S K C : ℝ}
    (ha : ∀ i,‖a i‖≤B) (hs : ∀ i,‖s i‖≤S)
    (hK : 0<K) (hC : 0≤C) (hInv : ‖D⁻¹‖≤K)
    (hRow : ∀ i,(∑ j,‖D⁻¹ i j‖)≤C) (hCol : ∀ j,(∑ i,‖D⁻¹ i j‖)≤C) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
    let Z := crossoverArcActualCanonicalSource b a s
    let t := (2*K)⁻¹
    let M₁ := ginibreScalarDiagonalIntervalSupport 1 x
    let Mₚ := ginibreScalarDiagonalIntervalSupport p x
    let F := 1+16*C*t*Real.exp M₁
    ‖(crossoverArcCenteredCompanionSourcePolynomial b y g D Z).coeff p‖≤
      (2*(3/2)^2*‖D.det‖)*(F^2*Real.exp Mₚ)*
        (((4*C)*((l+1:ℕ):ℝ)*(S+4*B))^p/(p.factorial:ℝ))/t^2 := by
  intro b Z t M₁ Mₚ F
  let mass := crossoverRankOnePhysicalMass b
  let u := crossoverRankOneAngularScalar y
  let v := crossoverRankOnePositiveNormal mass
  let z := crossoverRankOneReciprocalNormal mass
  let P := crossoverPairedNormalColumns (fun i ↦ g i*(v i:ℂ)) (fun i ↦ u i*(z i:ℂ))
  let Q := crossoverPairedNormalColumns (fun i ↦ u i*(g i*(v i:ℂ))) (fun i ↦ (z i:ℂ))
  let W := crossoverArcGaugedSource y Z
  let e := (Fintype.equivFin I).symm
  let f : Fin 2≃N := (Fintype.equivFinOfCardEq (by simp : Fintype.card N=2)).symm
  let D₀ := D.submatrix e e
  let W₀ := W.submatrix e e
  let P₀ := P.submatrix e f
  let Q₀ := Qᴴ.submatrix f e
  let E := Real.exp (M₁/2)/Real.sqrt ((l+1:ℕ):ℝ)
  let H := (S+4*B)^p*Real.exp Mₚ
  have hE : 0≤E := by unfold E; positivity
  have hB : 0≤B := (norm_nonneg _).trans (ha 0)
  have hS : 0≤S := (norm_nonneg _).trans (hs 0)
  have hH : 0≤H := by unfold H; positivity
  have hu (i : J) : ‖u i‖=1 := norm_crossoverRankOneAngularScalar y i
  obtain ⟨hp,hq⟩ : ‖P‖≤1 ∧ ‖Qᴴ‖≤1 := norm_crossoverArcPhysicalInputOutputNormals_le b y g hg
  have hv (i : J) : ‖(v i:ℂ)‖≤E := by
    unfold v crossoverRankOnePositiveNormal
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (crossoverRankOnePhysicalNormals_le_exp_support x i).1
  have hz (i : J) : ‖(z i:ℂ)‖≤E := by
    unfold z crossoverRankOneReciprocalNormal
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (crossoverRankOnePhysicalNormals_le_exp_support x i).2.1
  have hgv (i : J) : ‖g i*(v i:ℂ)‖≤E := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans (hv i)
  have hPE (i j) : ‖P₀ i j‖≤E := by
    change ‖P (e i) (f j)‖≤_
    rcases e i with i|i <;> rcases f j with j|j <;>
      simp only [P,crossoverPairedNormalColumns,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply,Matrix.zero_apply,norm_zero,norm_mul (u _),hu,one_mul]
    all_goals first | exact hgv _ | exact hz _ | exact hE
  have hQE (i j) : ‖Q₀ i j‖≤E := by
    change ‖star (Q (e j) (f i))‖≤_
    rw [norm_star]
    rcases e j with j|j <;> rcases f i with i|i <;>
      simp only [Q,crossoverPairedNormalColumns,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply,Matrix.zero_apply,norm_zero,norm_mul (u _),hu,one_mul]
    all_goals first | exact hgv _ | exact hz _ | exact hE
  have hDet : D₀.det=D.det := Matrix.det_submatrix_equiv_self e _
  have hDInv : D₀⁻¹=(D⁻¹).submatrix e e := Matrix.inv_submatrix_equiv D e e
  have hI₀ : ‖D₀⁻¹‖≤K := by rw [hDInv,ginibreL2OperatorNorm_submatrix_equiv]; exact hInv
  have hR i : (∑ j,‖D₀⁻¹ i j‖)≤C := by
    rw [hDInv]
    exact (e.sum_comp fun j ↦ ‖D⁻¹ (e i) j‖).trans_le (hRow (e i))
  have hC₀ j : (∑ i,‖D₀⁻¹ i j‖)≤C := by
    rw [hDInv]
    exact (e.sum_comp fun i ↦ ‖D⁻¹ i (e j)‖).trans_le (hCol (e j))
  have hM (r c : Fin p→Fin (Fintype.card I)) : ‖(W₀.submatrix r c).det‖≤H := by
    unfold W₀ H W Z
    rw [Matrix.submatrix_submatrix]
    simpa only [Fintype.card_fin] using
      norm_det_submatrix_crossoverArcGaugedActualSource_le hl x y a s ha hs (e ∘ r) (e ∘ c)
  have h := norm_coeff_crossoverBorderedSourcePolynomial_le_of_frames (p:=p)
    D₀ W₀ P₀ Q₀ (hDet.symm ▸ hD) hK hC hE hE hH hI₀
    (by unfold P₀; rwa [arc_rectangularNorm_reindex])
    (by unfold Q₀; rwa [arc_rectangularNorm_reindex]) hR hC₀ hPE hQE hM
  have hPoly : crossoverBorderedSourcePolynomial D₀ W₀ P₀ Q₀=
      crossoverArcCenteredCompanionSourcePolynomial b y g D Z :=
    crossoverBorderedSourcePolynomial_submatrix D W P Qᴴ e f
  rw [hPoly,hDet] at h
  refine h.trans_eq ?_
  have hCard : Fintype.card I=2*(l+1) := by simp; omega
  have hSquare : E*E=Real.exp M₁/((l+1:ℕ):ℝ) := by
    unfold E
    rw [div_mul_div_comm,← Real.exp_add,show M₁/2+M₁/2=M₁ by ring,
      Real.mul_self_sqrt (by positivity)]
  have hFactor : 1+2*(2:ℝ)^2*C*(t*E)*E*(Fintype.card I:ℝ)=F := by
    unfold F
    rw [hCard,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ = 1+16*C*t*(E*E)*((l+1:ℕ):ℝ) := by ring
      _ = _ := by rw [hSquare]; field_simp
  change ((↑(Nat.factorial 2)*(3/2)^2)*‖D.det‖)*
    ((2*C)^p*(1+2*(2:ℝ)^2*C*(t*E)*E*(Fintype.card (Fin (Fintype.card I)):ℝ))^2*
      H*((Fintype.card (Fin (Fintype.card I)):ℝ)^p/(p.factorial:ℝ)))/t^2=_
  rw [Fintype.card_fin,hFactor,hCard,Nat.cast_mul,Nat.cast_ofNat]
  unfold H
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.mul_one,Nat.cast_ofNat]
  simp only [mul_pow]
  ring_nf
  rw [show (2:ℝ)^(p*2)=4^p by rw [Nat.mul_comm,pow_mul]; norm_num]

end NHBandPoisson
