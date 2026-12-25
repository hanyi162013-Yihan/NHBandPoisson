module

public import NHBandPoisson.GinibrePhysicalConeFrameReadout
public import NHBandPoisson.GinibrePhysicalFrameHeight
public import NHBandPoisson.GinibreSimplexFrameReadout
public import NHBandPoisson.GinibreSchurGramFrameLift

/-! The normalized cone readout is the Gram field of the physical
frame in the retained Schur estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

set_option maxHeartbeats 4900000 in
theorem ginibreFramePhysicalAmplitude_gram_eq_normalizedCone (x : X) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    (fun i ↦ (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i)=
      ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x)) := by
  intro V
  let A := anchoredConeField (ginibreFrameClosedAnchoredReadout x)
  let H := ginibreFrameAnchoredPrefix x
  let S := ginibreFrameMassRoot l H
  let L := ((l+1:ℕ):ℝ)
  let s := Real.sqrt L
  let T := (s:ℂ) • S
  let B (i : J) := (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i
  have hL : 0<L := by unfold L; positivity
  have hs : 0<s := Real.sqrt_pos.mpr hL
  have hH (i : J) : IsUnit (H i) := (ginibreFrameActualTangentPrefix x i).isUnit
  have hS : S.PosDef := ginibreFrameMassRoot_posDef l H hH
  have hT : T.PosDef := hS.smul (Complex.pos_iff.mpr ⟨by simpa using hs,by simp⟩)
  have hSite (i : J) : B i=((L⁻¹:ℝ):ℂ) • (S⁻¹*A i*(S⁻¹)ᴴ) := by
    have h := ginibreFramePhysicalAmplitude_site_gram x i
    dsimp only at h
    convert h using 1
  have hMass (i : J) :
      S⁻¹*A i*(S⁻¹)ᴴ=ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i := by
    change S⁻¹*A i*(S⁻¹)ᴴ=(S⁻¹*H i)*(S⁻¹*H i)ᴴ
    rw [show A i=H i*(H i)ᴴ from ginibreFrameClosedAnchoredReadout_gram x i,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hSum : (∑ i,B i)=1 := by
    simp_rw [hSite,hMass]
    rw [← Finset.smul_sum,sum_ginibreFramePhysicalSiteMass,smul_smul]
    have hCast : ((L⁻¹:ℝ):ℂ)*(((l+1:ℝ)):ℂ)=1 := by
      have hEq : (l+1:ℝ)=L := by unfold L; push_cast; rfl
      rw [hEq,← Complex.ofReal_mul,inv_mul_cancel₀ hL.ne',Complex.ofReal_one]
    rw [hCast,one_smul]
  have hScale : (s:ℂ)*((L⁻¹:ℝ):ℂ)*(s:ℂ)=1 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,mul_right_comm,← pow_two,
      Real.sq_sqrt hL.le,mul_inv_cancel₀ hL.ne',Complex.ofReal_one]
  have hRec (i : J) : T*B i*Tᴴ=A i := by
    rw [hSite]
    have hInv : S*S⁻¹=1 :=
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
    calc
      _ = ((s:ℂ)*((L⁻¹:ℝ):ℂ)*(s:ℂ)) • (S*(S⁻¹*A i*(S⁻¹)ᴴ)*Sᴴ) := by
        simp only [T,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
          Matrix.smul_mul,Matrix.mul_smul,smul_smul]
        congr 1
        ring
      _ = S*(S⁻¹*A i*(S⁻¹)ᴴ)*Sᴴ := by rw [hScale,one_smul]
      _ = (S*S⁻¹)*A i*(S*S⁻¹)ᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hInv,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  change B=ginibreNormalizeSchurMassField A
  rw [show A=(fun i ↦ T*B i*Tᴴ) from (funext hRec).symm]
  exact (ginibreNormalizeSchurMassField_congruence_of_sum_eq_one B hSum hT).symm


set_option maxHeartbeats 2500000 in
theorem ginibreNormalizeSchurMassField_positive
    (A : J→M) (hA : ∀ i,(A i).PosDef) :
    (∀ i,(ginibreNormalizeSchurMassField A i).PosDef) ∧
      (∑ i,ginibreNormalizeSchurMassField A i)=1 := by
  have hTotal : (∑ i,A i).PosDef := Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hA i)
  obtain ⟨S,hS,hSS⟩ := exists_posDef_squareRoot hTotal
  have hRoot : CFC.sqrt (∑ i,A i)=S := by
    rw [← hSS,CFC.sqrt_mul_self S hS.posSemidef.nonneg]
  have hDet := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  constructor
  · intro i
    have hPos : (S⁻¹*A i*(S⁻¹)ᴴ).PosDef := by
      rw [← Matrix.star_eq_conjTranspose]
      exact hS.inv.isUnit.posDef_star_right_conjugate_iff.mpr (hA i)
    have hInvAdj : (S⁻¹)ᴴ=S⁻¹ := hS.inv.isHermitian.eq
    unfold ginibreNormalizeSchurMassField
    rw [hRoot]
    simpa only [hInvAdj] using hPos
  · simp only [ginibreNormalizeSchurMassField,hRoot]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,← hSS]
    calc
      _ = (S⁻¹*S)*(S*S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul S hDet,Matrix.mul_nonsing_inv S hDet,Matrix.one_mul]

set_option maxHeartbeats 3800000 in
theorem ginibreCanonicalConeFrame_aligned (x : X) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    Uᴴ*U=1 ∧ U*Uᴴ+Q*Qᴴ=1 ∧
      (∀ i,IsUnit (ginibreRingBlockRows Q i).det) ∧
      let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      ∀ i,(ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i=
        (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i := by
  intro B Q U
  let e := ginibreRingFramePivotLayout l (k+1)
  let A := anchoredConeField (ginibreFrameClosedAnchoredReadout x)
  have hA (i : J) : (A i).PosDef := by
    rw [show A i=_ from ginibreFrameClosedAnchoredReadout_gram x i]
    apply Matrix.PosDef.mul_conjTranspose_self
    exact Matrix.vecMul_injective_of_isUnit (ginibreFrameActualTangentPrefix x i).isUnit
  obtain ⟨hB,hSum⟩ := ginibreNormalizeSchurMassField_positive A hA
  have hBlock (i : J) :
      (ginibreRingBlockRows Q i).PosDef ∧
        (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i=B i :=
    ginibreGramBlockAmplitude_row_root B i (hB i)
  have hGram : Qᴴ*Q=1 := by
    calc
      _ = ∑ i : J,(ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i := by
        ext a b
        simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
          ginibreRingBlockRows,Matrix.submatrix_apply,id_eq]
        rw [Fintype.sum_prod_type]
      _ = _ := (Finset.sum_congr rfl (fun i _ ↦ (hBlock i).2)).trans hSum
  have hPivot : Qᴴ.submatrix id (e.symm ∘ Sum.inl)=ginibreRingBlockRows Q 0 := by
    ext a b
    have h := congrArg (fun D : M ↦ D a b) (hBlock 0).1.isHermitian.eq
    simpa only [Matrix.submatrix_apply,Matrix.conjTranspose_apply,Function.comp_apply,id_eq,
      e,ginibreRingFramePivotLayout_symm_inl,ginibreRingBlockRows] using h
  have hDet : ∀ i,IsUnit (ginibreRingBlockRows Q i).det :=
    fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hBlock i).1.isUnit
  have hFrame : (Matrix.fromCols Q U)ᴴ*Matrix.fromCols Q U=1 :=
    ginibreFrameComplement_frameGram e Q hGram (hPivot ▸ hDet 0)
  have hFull : Q*Qᴴ+U*Uᴴ=1 := by
    have h : Matrix.fromCols Q U*(Matrix.fromCols Q U)ᴴ=1 :=
      (Matrix.mul_eq_one_comm_of_equiv e).mpr hFrame
    rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows] at h
  refine ⟨ginibreFrameComplement_isometry e Q,by simpa only [add_comm] using hFull,hDet,?_⟩
  intro V i
  rw [(hBlock i).2]
  exact (congrFun (ginibreFramePhysicalAmplitude_gram_eq_normalizedCone x) i).symm 

end NHBandPoisson
