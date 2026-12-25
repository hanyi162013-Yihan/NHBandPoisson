module

public import NHBandPoisson.CrossoverArcCanonicalDeterminantComparison

/-! Uniform Frobenius and normal bounds for the centered physical and
ideal arc determinants on bounded-height charts. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "N" => Matrix (J⊕J) (Unit⊕Unit) ℂ
local notation "HS" => ginibreComplexFrobeniusSq

theorem norm_crossoverPairedNormalColumns_le_one (v z : J→ℂ)
    (hv : (∑ i,‖v i‖^2)≤1) (hz : (∑ i,‖z i‖^2)≤1) :
    ‖crossoverPairedNormalColumns v z‖≤1 := by
  let D (w : J→ℂ) : Matrix J Unit ℂ := Matrix.of fun i _ ↦ w i
  let m (w : J→ℂ) := ∑ i : J,‖w i‖^2
  have hD (w : J→ℂ) : (D w)ᴴ*D w=Matrix.diagonal (fun _ : Unit ↦ (m w:ℂ)) := by
    ext i j
    cases i
    cases j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,D,Matrix.of_apply,Matrix.diagonal_apply_eq]
    have h (i : J) : star (w i)*w i=((‖w i‖^2:ℝ):ℂ) := by
      rw [mul_comm,Complex.sq_norm]
      exact Complex.mul_conj (w i)
    simp only [h,← Complex.ofReal_sum,m]
  let R := crossoverPairedNormalColumns v z
  have hGram : Rᴴ*R=Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (m v:ℂ)) (fun _ : Unit ↦ (m z:ℂ))) := by
    change (Matrix.fromBlocks (D v) 0 0 (D z))ᴴ*Matrix.fromBlocks (D v) 0 0 (D z)=_
    simp only [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.conjTranspose_zero,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,hD,Matrix.fromBlocks_diagonal]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self R
  rw [hGram,Matrix.l2_opNorm_diagonal,← pow_two] at h
  have h' : ‖Sum.elim (fun _ : Unit ↦ (m v:ℂ)) (fun _ : Unit ↦ (m z:ℂ))‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hm (w : J→ℂ) : 0≤m w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    cases i with
    | inl _ => simpa only [Sum.elim_inl,Complex.norm_real,Real.norm_of_nonneg (hm v)] using hv
    | inr _ => simpa only [Sum.elim_inr,Complex.norm_real,Real.norm_of_nonneg (hm z)] using hz
  linarith only [sq_nonneg (‖R‖-1),h, h']

theorem norm_crossoverArcPhysicalInputOutputNormals_le (b y : J→ℝ) (g : J→ℂ) (hG : ∀ i,‖g i‖≤1) :
    let F := crossoverRankOnePhysicalMass b
    let u := crossoverRankOneAngularScalar y
    let v := crossoverRankOnePositiveNormal F
    let z := crossoverRankOneReciprocalNormal F
    let P := crossoverPairedNormalColumns (fun i ↦ g i*(v i:ℂ)) (fun i ↦ u i*(z i:ℂ))
    let Q := crossoverPairedNormalColumns (fun i ↦ u i*(g i*(v i:ℂ))) (fun i ↦ (z i:ℂ))
    ‖P‖≤1 ∧ ‖Qᴴ‖≤1 := by
  intro F u v z P Q
  have hF (i : J) : 0<F i := crossoverRankOnePhysicalMass_pos b i
  have hv : (∑ i,‖(v i:ℂ)‖^2)=1 := sum_sq_norm_crossoverRankOnePositiveNormal F hF
    (sum_crossoverRankOnePhysicalMass b)
  have hz : (∑ i,‖(z i:ℂ)‖^2)=1 := sum_sq_norm_crossoverRankOneReciprocalNormal F hF
  have hu (i : J) : ‖u i‖=1 := norm_crossoverRankOneAngularScalar y i
  have hgv : (∑ i,‖g i*(v i:ℂ)‖^2)≤1 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hv
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hG i)) 2
  refine ⟨norm_crossoverPairedNormalColumns_le_one _ _ hgv ?_,?_⟩
  · simpa only [norm_mul,hu,one_mul] using hz.le
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_crossoverPairedNormalColumns_le_one _ _ (by simpa only [norm_mul,hu,one_mul] using hgv) hz.le

theorem ginibreComplexFrobeniusSq_crossoverArcPhysicalCausalTop_le
    (b : J→ℝ) (g : J→ℂ) (t : ℂ) {R : ℝ} (hR₀ : 0≤R) (hG : ∀ i,‖g i‖≤1)
    (hR : ∀ i j,Real.sqrt (crossoverRankOnePhysicalMass b i)/Real.sqrt (crossoverRankOnePhysicalMass b j)≤R) :
    HS (crossoverArcPhysicalCausalTop b (fun i ↦ t*g i))≤(l+1:ℝ)^2*(‖t‖*R)^2 := by
  have h (i j : J) : ‖crossoverArcPhysicalCausalTop b (fun k ↦ t*g k) i j‖≤‖t‖*R := by
    unfold crossoverArcPhysicalCausalTop crossoverArcAmplitudeStaircase
    rw [Matrix.diagonal_mul,Matrix.of_apply]
    by_cases hij : j < i
    · rw [ite_eq_left hij,norm_mul,norm_mul t,← Complex.ofReal_div,Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (hG i)) (hR i j) (by positivity) (norm_nonneg _)
    · simp [hij,mul_nonneg (norm_nonneg t) hR₀]
  unfold ginibreComplexFrobeniusSq
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_
  simp [Nat.cast_succ,pow_two,mul_assoc]

theorem l2_norm_crossoverRankOneNormalReciprocal_center_le : ‖crossoverRankOneNormalReciprocal 0‖≤3/2 := by
  have h : crossoverRankOneNormalReciprocal 0=Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (1:ℂ))
      (fun _ : Unit ↦ (3/2:ℂ))) := by
    unfold crossoverRankOneNormalReciprocal
    simp only [norm_zero,zero_pow (by decide : 2≠0),sub_zero,Complex.ofReal_one,inv_one,one_smul]
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.fromBlocks_diagonal]
    congr 1
    funext i
    cases i <;> simp [Pi.smul_apply,smul_eq_mul]
  rw [h,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  cases i <;> norm_num [norm_div]

theorem crossoverArcIdealForward_normalInput (b y : J→ℝ) (g : J→ℂ) (t : ℂ) :
    let F := crossoverRankOnePhysicalMass b
    let u := crossoverRankOneAngularScalar y
    let v := crossoverRankOnePositiveNormal F
    let z := crossoverRankOneReciprocalNormal F
    let P := crossoverPairedNormalColumns (fun i ↦ g i*(v i:ℂ)) (fun i ↦ u i*(z i:ℂ))
    (crossoverArcIdealForwardPhysicalBorder b y g t).toBlocks₁₂=P*crossoverRankOneNormalReciprocal 0 := by
  intro F u v z P
  unfold crossoverArcIdealForwardPhysicalBorder P crossoverPairedNormalColumns crossoverRankOneNormalReciprocal
  simp only [Matrix.toBlocks_fromBlocks₁₂,Matrix.fromBlocks_multiply,Matrix.mul_zero,smul_zero,
    Matrix.mul_smul,Matrix.mul_one,add_zero,zero_add,norm_zero,zero_pow (by decide : 2≠0),sub_zero,
    Complex.ofReal_one,inv_one,one_smul]
  ext (i|i) (j|j) <;> rfl

private theorem arcFrobeniusSq_fromBlocks_offDiagonal (U V : M) :
    HS (Matrix.fromBlocks (0:M) U V 0)=HS U+HS V := by
  simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero,
    zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero,zero_add]
  exact add_comm _ _

set_option maxHeartbeats 2700000 in
theorem ginibreComplexFrobeniusSq_crossoverArcIdealPhysicalShifts_le
    (b y : J→ℝ) (g : J→ℂ) (t : ℂ) {R : ℝ} (hR₀ : 0≤R) (hG : ∀ i,‖g i‖≤1)
    (hR : ∀ i j,Real.sqrt (crossoverRankOnePhysicalMass b i)/Real.sqrt (crossoverRankOnePhysicalMass b j)≤R) :
    let F := crossoverArcIdealForwardPhysicalBorder b y g t
    let T := crossoverArcIdealBackwardPhysicalShift b y g t
    HS T≤(13/4:ℝ)*(l+1:ℝ)^2*(‖t‖*R)^2 ∧
      HS (F.toBlocks₁₁-1)≤(13/4:ℝ)*(l+1:ℝ)^2*(‖t‖*R)^2 := by
  intro F T
  let Z := crossoverArcPhysicalCausalTop b (fun i ↦ t*g i)
  let u := crossoverRankOneAngularScalar y
  let h (i : J) := (Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ)
  let f (i : J) := conj (g i)*h i*conj (u i)
  let v := crossoverArcPhysicalCausalReciprocal b y
  let B := ((3/2:ℂ)*conj t) • crossoverArcForwardCausalOuter v f
  let L := (l+1:ℝ)
  let C := L^2*(‖t‖*R)^2
  have hZ : HS Z≤C := ginibreComplexFrobeniusSq_crossoverArcPhysicalCausalTop_le b g t hR₀ hG hR
  have hB (i j : J) : ‖B i j‖≤(3/2:ℝ)*(‖t‖*R) := by
    unfold B crossoverArcForwardCausalOuter
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hij : j < i
    · simp only [crossoverStaircaseMinor,id_eq,hij,ite_true,mul_one,v,crossoverArcPhysicalCausalReciprocal,
        f,norm_mul,norm_div,Complex.norm_conj,norm_crossoverRankOneAngularScalar,one_div,mul_one]
      rw [show ‖(3:ℂ)‖/‖(2:ℂ)‖=(3/2:ℝ) by norm_num,
        show ‖u j‖=1 from norm_crossoverRankOneAngularScalar y j,mul_one]
      change (3/2:ℝ)*‖t‖*(‖h i‖⁻¹*(‖g j‖*‖h j‖))≤_
      have hm : ‖h j‖*‖h i‖⁻¹≤R := by
        simpa only [h,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv] using hR j i
      calc
        _=(3/2:ℝ)*‖t‖*(‖g j‖*(‖h j‖*‖h i‖⁻¹)) := by ring
        _≤(3/2:ℝ)*‖t‖*R := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (by positivity) (hG j)).trans hm) (by positivity)
        _=_ := by ring
    · simp [crossoverStaircaseMinor,hij,mul_nonneg (norm_nonneg t) hR₀]
  have hBs : HS B≤(9/4:ℝ)*C := by
    unfold ginibreComplexFrobeniusSq
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hB i j) 2).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold C L
    push_cast
    ring
  have hT : T=Matrix.fromBlocks (0:M) Z ((3/2:ℝ) • crossoverArcGaugedSourceLower y Z) 0 := rfl
  have hSmul (A : M) : HS ((3/2:ℝ) • A)=(9/4:ℝ)*HS A := by
    have h : ‖((3/2:ℝ):ℂ)‖^2=(9/4:ℝ) := by norm_num
    simp only [ginibreComplexFrobeniusSq,Matrix.smul_apply,Complex.real_smul,norm_mul,mul_pow,h,Finset.mul_sum]
  have hF : F.toBlocks₁₁-1=Matrix.fromBlocks (0:M) Z B 0 := by
    unfold F crossoverArcIdealForwardPhysicalBorder
    rw [Matrix.toBlocks_fromBlocks₁₁,show (1:Matrix (J⊕J) (J⊕J) ℂ)=
      Matrix.fromBlocks (1:M) 0 0 (1:M) from Matrix.fromBlocks_one.symm]
    have hTop : t • crossoverArcForwardCausalOuter (fun i ↦ g i*h i) (fun i ↦ (h i)⁻¹)=Z := by
      ext i j
      by_cases hij : j < i <;> simp [Z,crossoverArcPhysicalCausalTop,crossoverArcAmplitudeStaircase,
        crossoverArcForwardCausalOuter,crossoverStaircaseMinor,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.smul_apply,smul_eq_mul,hij,div_eq_mul_inv,h] <;> ring
    rw [hTop]
    ext (i|i) (j|j) <;> simp [B,v,f,u,h,Matrix.one_apply]
  constructor
  · rw [hT,arcFrobeniusSq_fromBlocks_offDiagonal,hSmul,ginibreComplexFrobeniusSq_crossoverArcGaugedSourceLower]
    calc
      _ ≤ C+(9/4:ℝ)*C := add_le_add hZ (mul_le_mul_of_nonneg_left hZ (by norm_num))
      _ = _ := by unfold C L; push_cast; ring
  · rw [hF,arcFrobeniusSq_fromBlocks_offDiagonal]
    exact (add_le_add hZ hBs).trans_eq (by unfold C L; push_cast; ring)

end NHBandPoisson
