module

public import NHBandPoisson.CrossoverRankOneNormalResidualBound
public import NHBandPoisson.CrossoverRankOneChartFrames

/-! Normalized positive and compact rank-one frames give the
cyclic variation bounds needed for the bordered normal minor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "N" => Matrix (J ⊕ J) (Unit ⊕ Unit) ℂ

theorem norm_crossoverPairedNormalColumns_eq_one (v z : J → ℂ)
    (hv : (∑ i, ‖v i‖^2)=1) (hz : (∑ i, ‖z i‖^2)=1) :
    ‖crossoverPairedNormalColumns v z‖=1 := by
  let D (w : J → ℂ) : Matrix J Unit ℂ := Matrix.of fun i _ ↦ w i
  have hD (w : J → ℂ) (h : (∑ i, ‖w i‖^2)=1) : (D w)ᴴ*D w=1 := by
    ext i j
    cases i
    cases j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,D,Matrix.of_apply,Matrix.one_apply_eq]
    have hTerm (i : J) : star (w i)*w i = (((‖w i‖^2:ℝ)):ℂ) := by
      rw [mul_comm,Complex.sq_norm]
      exact Complex.mul_conj (w i)
    simp_rw [hTerm]
    rw [← Complex.ofReal_sum,h,Complex.ofReal_one]
  let R := crossoverPairedNormalColumns v z
  have hGram : Rᴴ*R=1 := by
    change (Matrix.fromBlocks (D v) 0 0 (D z))ᴴ * Matrix.fromBlocks (D v) 0 0 (D z)=_
    simp only [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.conjTranspose_zero,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,hD v hv,hD z hz,Matrix.fromBlocks_one]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self R
  rw [hGram,norm_one,← pow_two] at h
  exact (sq_eq_sq₀ (norm_nonneg R) zero_le_one).mp (by simpa only [one_pow] using h.symm)

def crossoverRankOneAngularScalar (y : J → ℝ) (i : J) : ℂ :=
  (Additive.toMul (cyclicPrefixValues (Circle.expHom ∘ y) i) : Circle)

theorem norm_crossoverRankOneAngularScalar (y : J → ℝ) (i : J) :
    ‖crossoverRankOneAngularScalar y i‖=1 := by simp [crossoverRankOneAngularScalar]

theorem crossoverRankOneAngularScalar_forward (y : J → ℝ) (m : ℤ)
    (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) (i : J) :
    crossoverRankOneAngularScalar y (finRotate (l+1) i) =
      crossoverRankOneAngularScalar y i*Complex.exp (Complex.I*(y i:ℂ)) := by
  let s := Circle.expHom ∘ y
  let u (j : J) := Additive.toMul (cyclicPrefixValues s j)
  have hs : (∑ j, s j)=0 := by
    change (∑ j, Circle.expHom (y j))=0
    rw [← map_sum,hy]
    exact Circle.exp_two_pi_mul_int m
  have h : u (finRotate (l+1) i)/u i=Circle.exp (y i) :=
    congrArg Additive.toMul (cyclicPrefixValues_difference s hs i)
  have he := div_eq_iff_eq_mul.mp h
  change (u (finRotate (l+1) i):ℂ) = (u i:ℂ)*Complex.exp (Complex.I*(y i:ℂ))
  rw [he,Circle.coe_mul,Circle.coe_exp]
  ring

private theorem norm_crossoverRankOneNormal_ratio_sub_le {p r q : ℂ} {ρ : ℝ}
    (hρ : ρ≤1) (hr : ‖r‖≤ρ) (h : q=p*Complex.exp r) :
    ‖q-p‖≤(3*ρ)*‖p‖ := by
  rw [h,← mul_sub_one,norm_mul]
  have hR : ‖Complex.exp r-1‖ ≤ ‖r‖*Real.exp ‖r‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp r 1
  have hUp : Real.exp ‖r‖≤3 := (Real.exp_le_exp.mpr (hr.trans hρ)).trans Real.exp_one_lt_three.le
  exact (mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul hr hUp (Real.exp_nonneg _) ((norm_nonneg _).trans hr)))
    (norm_nonneg _)).trans_eq (by ring)

def crossoverRankOnePositiveNormal (F : J → ℝ) (i : J) : ℝ :=
  Real.sqrt (F i/((l+1:ℕ):ℝ))

def crossoverRankOneReciprocalNormal (F : J → ℝ) (i : J) : ℝ :=
  Real.sqrt ((F i)⁻¹/(∑ j, (F j)⁻¹))

theorem sum_sq_norm_crossoverRankOnePositiveNormal (F : J → ℝ)
    (hF : ∀ i, 0<F i) (hSum : (∑ i, F i)=((l+1:ℕ):ℝ)) :
    (∑ i, ‖(crossoverRankOnePositiveNormal F i:ℂ)‖^2)=1 := by
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,crossoverRankOnePositiveNormal,
    Real.sq_sqrt (div_nonneg (hF _).le hL.le)]
  rw [← Finset.sum_div,hSum,div_self hL.ne']

theorem sum_sq_norm_crossoverRankOneReciprocalNormal (F : J → ℝ) (hF : ∀ i, 0<F i) :
    (∑ i, ‖(crossoverRankOneReciprocalNormal F i:ℂ)‖^2)=1 := by
  have hS : 0 < ∑ i, (F i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hF i)) Finset.univ_nonempty
  simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,crossoverRankOneReciprocalNormal,
    Real.sq_sqrt (div_nonneg (inv_nonneg.mpr (hF _).le) hS.le)]
  rw [← Finset.sum_div,div_self hS.ne']

theorem norm_crossoverRankOnePhysicalNormalResidual_le (a : ℂ) (ha : ‖a‖≤1)
    (b y : J → ℝ) (hb : (∑ i, b i)=0) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ))
    {ρ : ℝ} (hρ : 0≤ρ) (hρ' : ρ≤1) (hSize : ∀ i, |b i|+|y i|≤ρ) :
    let F := crossoverRankOnePhysicalMass b
    let v := crossoverRankOnePositiveNormal F
    let z := crossoverRankOneReciprocalNormal F
    let u := crossoverRankOneAngularScalar y
    let R := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*z i)
    ‖ginibreFlatAugmentedSiteEdge (l+1) a*R-R*crossoverRankOneNormalEigenvalues a‖≤3*ρ := by
  intro F v z u R
  let S : Equiv.Perm J := finRotate (l+1)
  have hF (i : J) : 0<F i := crossoverRankOnePhysicalMass_pos b i
  have hF' (i : J) : F (S i)=F i*Real.exp (b i) := by
    have h := (div_eq_iff (hF i).ne').mp (crossoverRankOnePhysicalMass_ratio b hb i)
    simpa only [mul_comm] using h
  have hv (i : J) : v (S i)=v i*Real.exp (b i/2) := by
    have hArg : 0≤F i/((l+1:ℕ):ℝ) := div_nonneg (hF i).le (by positivity)
    unfold v crossoverRankOnePositiveNormal
    rw [hF',mul_div_right_comm,Real.sqrt_mul hArg,← Real.exp_half]
  have hz (i : J) : z (S i)=z i*Real.exp (-b i/2) := by
    have hi : (F (S i))⁻¹=(F i)⁻¹*Real.exp (-b i) := by
      rw [hF',Real.exp_neg]
      field_simp [(hF i).ne',(Real.exp_pos (b i)).ne']
    have hArg : 0≤(F i)⁻¹/(∑ j, (F j)⁻¹) :=
      div_nonneg (inv_nonneg.mpr (hF i).le) (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hF j).le)
    unfold z crossoverRankOneReciprocalNormal
    rw [hi,mul_div_right_comm,Real.sqrt_mul hArg,← Real.exp_half]
  let Q (i : J) := (-(b i:ℂ)/2)+Complex.I*(y i:ℂ)
  have hQ (i : J) : ‖Q i‖≤ρ := by
    have h := norm_add_le (-(b i:ℂ)/2) (Complex.I*(y i:ℂ))
    simp only [norm_div,norm_neg,Complex.norm_real,Complex.norm_ofNat,Real.norm_eq_abs,
      norm_mul,Complex.norm_I,one_mul] at h
    exact h.trans (by linarith only [hSize i,abs_nonneg (b i)])
  have hV (i : J) : ‖(v (S i):ℂ)-(v i:ℂ)‖≤(3*ρ)*‖(v i:ℂ)‖ := by
    apply norm_crossoverRankOneNormal_ratio_sub_le (r:=((b i/2:ℝ):ℂ)) hρ'
    · simp only [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      linarith only [hSize i,abs_nonneg (y i),abs_nonneg (b i)]
    · rw [hv,Complex.ofReal_mul,Complex.ofReal_exp]
  let Z (i : J) := u i*z i
  have hZ (i : J) : Z (S i)=Z i*Complex.exp (Q i) := by
    unfold Z Q
    rw [show u (S i)=u i*Complex.exp (Complex.I*(y i:ℂ)) from crossoverRankOneAngularScalar_forward y m hy i,
      hz,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,
      Complex.exp_add]
    ring
  have hZ₁ (i : J) : ‖Z (S i)-Z i‖≤(3*ρ)*‖Z i‖ :=
    norm_crossoverRankOneNormal_ratio_sub_le hρ' (hQ i) (hZ i)
  have hZ₂ (i : J) : ‖Z (S.symm i)-Z i‖≤(3*ρ)*‖Z i‖ := by
    apply norm_crossoverRankOneNormal_ratio_sub_le (r:=-(Q (S.symm i))) hρ'
    · rw [norm_neg]
      exact hQ _
    · have h := hZ (S.symm i)
      rw [S.apply_symm_apply] at h
      rw [h,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  have h₁ : (∑ i, ‖(v i:ℂ)‖^2)=1 :=
    sum_sq_norm_crossoverRankOnePositiveNormal F hF (sum_crossoverRankOnePhysicalMass b)
  have h₂ : (∑ i, ‖Z i‖^2)=1 := by
    simp only [Z,norm_mul,show ∀ i, ‖u i‖=1 from norm_crossoverRankOneAngularScalar y,one_mul]
    exact sum_sq_norm_crossoverRankOneReciprocalNormal F hF
  exact norm_crossoverFlatNormal_residual_le a ha _ Z h₁.le h₂.le (by positivity) hV hZ₁ hZ₂

theorem norm_crossoverRankOnePhysicalNormalMinor_sub_overlap_le
    (a : ℂ) (ha : ‖a‖^2<1)
    (D : Matrix (J ⊕ J) (J ⊕ J) ℂ) (hD : IsUnit D.det)
    {K : ℝ} (hK : 1≤K) (hDinv : ‖D⁻¹‖≤K) (hRec : ‖crossoverRankOneNormalReciprocal a‖≤K)
    (b y : J → ℝ) (hb : (∑ i, b i)=0) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ))
    {ρ : ℝ} (hρ : 0≤ρ) (hρ' : ρ≤1) (hSize : ∀ i, |b i|+|y i|≤ρ) :
    let F := crossoverRankOnePhysicalMass b
    let U := crossoverRankOneAngularScalar y
    let v := crossoverRankOnePositiveNormal F
    let z := crossoverRankOneReciprocalNormal F
    let L := crossoverPairedNormalColumns (fun i ↦ U i*v i) (fun i ↦ (z i:ℂ))
    let R := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ U i*z i)
    let JF := (∑ i, (F i)⁻¹)/((l+1:ℕ):ℝ)
    let d := (((1-‖a‖^2:ℝ):ℂ)⁻¹*(3/2:ℂ))
    ‖(JF:ℂ)*(Lᴴ*D⁻¹*R).det/d -
      ((∑ i, (F i:ℂ)*star (U i))/((l+1:ℕ):ℂ))*((∑ i, ((F i:ℂ)⁻¹)*U i)/((l+1:ℕ):ℂ))‖ ≤
      4*JF*K^4*(‖D-ginibreFlatAugmentedSiteEdge (l+1) a‖+3*ρ) := by
  intro F U v z L R JF d
  have ha' : ‖a‖≤1 := by nlinarith only [ha,norm_nonneg a,sq_nonneg (‖a‖-1)]
  have hF (i : J) : 0<F i := crossoverRankOnePhysicalMass_pos b i
  have hV : (∑ i, ‖(v i:ℂ)‖^2)=1 :=
    sum_sq_norm_crossoverRankOnePositiveNormal F hF (sum_crossoverRankOnePhysicalMass b)
  have hZ : (∑ i, ‖(z i:ℂ)‖^2)=1 := sum_sq_norm_crossoverRankOneReciprocalNormal F hF
  have hU (i : J) : ‖U i‖=1 := norm_crossoverRankOneAngularScalar y i
  have hL : ‖L‖≤1 := (norm_crossoverPairedNormalColumns_eq_one _ _
    (by simp only [norm_mul,hU,one_mul,hV]) hZ).le
  have hR : ‖R‖≤1 := (norm_crossoverPairedNormalColumns_eq_one _ _ hV
    (by simp only [norm_mul,hU,one_mul,hZ])).le
  have hResidual := norm_crossoverRankOnePhysicalNormalResidual_le a ha' b y hb m hy hρ hρ' hSize
  have hDet := norm_det_crossoverRankOneNormalMinor_error_le a ha D hD L R hL hR hK hDinv hRec
  have hCmp : ‖(Lᴴ*D⁻¹*R).det-(Lᴴ*R*crossoverRankOneNormalReciprocal a).det‖ ≤
      4*K^4*(‖D-ginibreFlatAugmentedSiteEdge (l+1) a‖+3*ρ) :=
    hDet.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hResidual) (by positivity))
  have hOverlap := crossoverRankOneNormalOverlap_withJacobian a ha F hF U
  have hCast : (l:ℝ)+1=((l+1:ℕ):ℝ) := by push_cast; rfl
  dsimp only at hOverlap
  rw [hCast] at hOverlap
  simp only [Complex.ofReal_natCast] at hOverlap
  change (JF:ℂ)*(Lᴴ*R*crossoverRankOneNormalReciprocal a).det/d = _ at hOverlap
  rw [← hOverlap,← sub_div,← mul_sub,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hJF : 0≤JF := by
    unfold JF
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hF i).le) (by positivity)
  rw [abs_of_nonneg hJF]
  have hd₀ : 0<(1-‖a‖^2:ℝ) := sub_pos.mpr ha
  have hd₁ : (1-‖a‖^2:ℝ)≤1 := sub_le_self _ (sq_nonneg _)
  have hd : 1≤‖d‖ := by
    unfold d
    rw [norm_mul,norm_inv,norm_div,Complex.norm_ofNat,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hd₀]
    have hh := (inv_anti₀ hd₀ hd₁)
    rw [inv_one] at hh
    linarith
  calc
    _ ≤ JF*‖(Lᴴ*D⁻¹*R).det-(Lᴴ*R*crossoverRankOneNormalReciprocal a).det‖ :=
      div_le_self (by positivity) hd
    _ ≤ JF*(4*K^4*(‖D-ginibreFlatAugmentedSiteEdge (l+1) a‖+3*ρ)) :=
      mul_le_mul_of_nonneg_left hCmp hJF
    _ = _ := by ring

end NHBandPoisson
