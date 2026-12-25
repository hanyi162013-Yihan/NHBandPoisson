module

public import NHBandPoisson.GinibreFrameTangentFourierDeterminant
public import NHBandPoisson.GinibreFrameGaussianRowRegression

/-! Fourier diagonalization gives uniform positive upper and lower
bounds on the unrestricted cyclic covariance for a shear row. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

def ginibreCyclicComplexRowPrecision (n : ℕ) (q : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Complex.ofRealHom.mapMatrix (flatScorePrecision q (n+1))

def ginibreCyclicComplexRowCovariance (n : ℕ) (q W : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  ((W⁻¹:ℝ):ℂ) • (ginibreCyclicComplexRowPrecision n q)⁻¹

theorem ginibreCyclicComplexRowPrecision_eq_average (n : ℕ) (q : ℝ) :
    ginibreCyclicComplexRowPrecision n q =
      ((1/3:ℝ):ℂ) • (1+((1-2*q:ℝ):ℂ) • ginibreCycleAveragingComplex (n+1)) := by
  unfold ginibreCyclicComplexRowPrecision
  rw [flatScorePrecision_eq_cycleAverage n.succ q]
  let f := Complex.ofRealHom
  change f.mapMatrix _=_
  have h (c : ℝ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
      f.mapMatrix (c • A)=(c:ℂ) • f.mapMatrix A := by
    ext i j
    exact Complex.ofReal_mul _ _
  rw [h,map_add,map_one,h]
  rw [show f.mapMatrix (ginibreCycleAveragingMatrix (n+1))=_ from map_ginibreCycleAveragingMatrix _]

theorem ginibreCyclicComplexRowPrecision_fourier (n : ℕ) (q : ℝ) :
    let U := (ginibreUnitaryCycleFourier n).val
    let d (i : Fin (n+1)) := (1+(1-2*q)*cycleAveragingFourierValue (n+1) i)/3
    Uᴴ*ginibreCyclicComplexRowPrecision n q*U=Matrix.diagonal (fun i ↦ (d i:ℂ)) := by
  intro U d
  let P := ginibreCycleAveragingComplex (n+1)
  have hP : Uᴴ*P*U=Matrix.diagonal (fun i : Fin (n+1) ↦ (cycleAveragingFourierValue (n+1) i:ℂ)) :=
    ginibreUnitaryCycleFourier_diagonalizes_average n
  rw [ginibreCyclicComplexRowPrecision_eq_average]
  change Uᴴ*(((1/3:ℝ):ℂ) • (1+((1-2*q:ℝ):ℂ) • P))*U=_
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
    complexUnitary_conjTranspose_mul (ginibreUnitaryCycleFourier n),Matrix.mul_smul,Matrix.smul_mul,hP]
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply_eq,Matrix.diagonal_apply_eq,
      d,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  · simp [Matrix.one_apply_ne hij,Matrix.diagonal_apply_ne _ hij]

theorem ginibreCyclicComplexRowCovariance_bounds {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W) (n : ℕ) :
    let a := 3/(2*W)
    let b := 3/(min (2/3:ℝ) (2*δ)*W)
    let K := ginibreCyclicComplexRowCovariance n q W
    K.PosDef ∧ (K-(a:ℂ) • 1).PosSemidef ∧ ((b:ℂ) • 1-K).PosSemidef := by
  intro a b K
  let u := ginibreUnitaryCycleFourier n
  let U := u.val
  let c := min (2/3:ℝ) (2*δ)
  let d (i : Fin (n+1)) := (1+(1-2*q)*cycleAveragingFourierValue (n+1) i)/3
  let g (i : Fin (n+1)) := W⁻¹*(d i)⁻¹
  let D := Matrix.diagonal (fun i ↦ (d i:ℂ))
  let G := Matrix.diagonal (fun i ↦ (g i:ℂ))
  let H := ginibreCyclicComplexRowPrecision n q
  have hc : 0<c := by unfold c; positivity
  have hd (i : Fin (n+1)) : c/3≤d i ∧ d i≤2/3 := by
    obtain ⟨h₁,h₂⟩ := cycleAveraging_massive_factor_bounds hδ hq hBulk (n+1) i
    exact ⟨div_le_div_of_nonneg_right h₁ (by norm_num),div_le_div_of_nonneg_right h₂ (by norm_num)⟩
  have hdp (i : Fin (n+1)) : 0<d i := (show 0<c/3 by positivity).trans_le (hd i).1
  have hUp : U*Uᴴ=1 := complexUnitary_mul_conjTranspose u
  have hUm : Uᴴ*U=1 := complexUnitary_conjTranspose_mul u
  have h' : Uᴴ*H*U=D := ginibreCyclicComplexRowPrecision_fourier n q
  have he : H=U*D*Uᴴ := by
    rw [← h',← Matrix.mul_assoc U (Uᴴ*H) U,← Matrix.mul_assoc U Uᴴ H,hUp,
      Matrix.one_mul,Matrix.mul_assoc,hUp,Matrix.mul_one]
  let D' := Matrix.diagonal (fun i ↦ (((d i)⁻¹:ℝ):ℂ))
  have hInvD : D'*D=1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert (Matrix.diagonal_one : Matrix.diagonal (fun _ : Fin (n+1) ↦ (1:ℂ))=1) using 2
    funext i
    exact_mod_cast inv_mul_cancel₀ (hdp i).ne'
  have hInv : H⁻¹=U*D'*Uᴴ := by
    apply Matrix.inv_eq_left_inv
    rw [he,Matrix.mul_assoc (U*D') Uᴴ,← Matrix.mul_assoc Uᴴ (U*D) Uᴴ,
      ← Matrix.mul_assoc Uᴴ U D,hUm,Matrix.one_mul,← Matrix.mul_assoc (U*D') D Uᴴ,
      Matrix.mul_assoc U D' D,hInvD,Matrix.mul_one,hUp]
  have hG : K=U*G*Uᴴ := by
    change ((W⁻¹:ℝ):ℂ) • H⁻¹=_
    rw [hInv,← Matrix.smul_mul,← Matrix.mul_smul]
    have hs : ((W⁻¹:ℝ):ℂ) • D'=G := by
      ext i j
      by_cases hij : i=j <;> simp [D',G,g,hij,Complex.ofReal_mul]
    rw [hs]
  have hg (i : Fin (n+1)) : a≤g i ∧ g i≤b := by
    obtain ⟨h₁,h₂⟩ := hd i
    have hl := mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by norm_num : (0:ℝ)<2/3) (hdp i)).mpr h₂)
      (inv_nonneg.mpr hW.le)
    have hu := mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hdp i) (show (0:ℝ)<c/3 by positivity)).mpr h₁)
      (inv_nonneg.mpr hW.le)
    constructor
    · refine (le_of_eq ?_).trans hl
      unfold a
      field_simp
    · refine hu.trans_eq ?_
      change W⁻¹*(c/3)⁻¹=3/(c*W)
      field_simp
  have hGp : G.PosDef := Matrix.PosDef.diagonal (fun i ↦ by
    have ha : 0<a := by unfold a; positivity
    exact Complex.pos_iff.mpr ⟨ha.trans_le (hg i).1,rfl⟩)
  have hUN : IsUnit U := (Unitary.toUnits u).isUnit
  have hAg (s : ℝ) : (s:ℂ) • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) =
      Matrix.diagonal (fun _ ↦ (s:ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  have hL : (G-(a:ℂ) • 1).PosSemidef := by
    rw [hAg,Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i ↦ by
      rw [← Complex.ofReal_sub]
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hg i).1,rfl⟩
  have hU : ((b:ℂ) • 1-G).PosSemidef := by
    rw [hAg,Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i ↦ by
      rw [← Complex.ofReal_sub]
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hg i).2,rfl⟩
  rw [hG]
  refine ⟨?_,?_,?_⟩
  · simpa only [Matrix.star_eq_conjTranspose] using hUN.posDef_star_right_conjugate_iff.mpr hGp
  · simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hUp] using
      hL.mul_mul_conjTranspose_same U
  · simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hUp] using
      hU.mul_mul_conjTranspose_same U

end NHBandPoisson
