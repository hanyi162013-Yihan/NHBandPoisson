module

public import NHBandPoisson.GinibreBandedInverse
public import Mathlib.Analysis.Matrix.PosDef

/-! Uniform bounds on a matrix and its inverse give a contracting Gram iteration. -/

@[expose] public noncomputable section

open Matrix Unitary
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

theorem norm_ginibreGramIteration_le
    (A : M) (hA : IsUnit A.det) {M₀ K : ℝ} (hM : 1≤M₀) (hK : 1≤K)
    (hA₀ : ‖A‖≤M₀) (hAK : ‖A⁻¹‖≤K) :
    ‖(1:M)-(M₀^2)⁻¹ • (Aᴴ*A)‖≤1-((M₀*K)^2)⁻¹ := by
  let G := Aᴴ*A
  have hG₀ : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hGUnit : IsUnit G.det := by
    unfold G
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    exact hA.star.mul hA
  have hG : G.PosDef := hG₀.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det G).mpr hGUnit)
  let hH : G.IsHermitian := hG.isHermitian
  let U := hH.eigenvectorUnitary
  let f := hH.eigenvalues
  let D := Matrix.diagonal (fun i ↦ (f i:ℂ))
  let E := Matrix.diagonal (fun i ↦ ((f i:ℂ))⁻¹)
  have hU : (U:M)*(U:M)ᴴ=1 := Unitary.mul_star_self_of_mem U.property
  have hU' : (U:M)ᴴ*(U:M)=1 := Unitary.star_mul_self_of_mem U.property
  have hDiag : G=(U:M)*D*(U:M)ᴴ := by
    have h := hH.spectral_theorem
    change G=conjStarAlgAut ℂ M U D at h
    simpa only [conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using h
  have hNorm (B : M) : ‖(U:M)*B*(U:M)ᴴ‖=‖B‖ := by
    change ‖(U:M)*B*(↑(star U):M)‖=‖B‖
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  have hPos (i : I) : 0<f i := hG.eigenvalues_pos i
  have hDE : D*E=1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hPos i).ne')
  have hInvDiag : G⁻¹=(U:M)*E*(U:M)ᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [hDiag]
    calc
      _ = (U:M)*D*((U:M)ᴴ*(U:M))*E*(U:M)ᴴ := by noncomm_ring
      _ = _ := by rw [hU',Matrix.mul_one,Matrix.mul_assoc (U:M) D E,hDE,Matrix.mul_one,hU]
  have hGI : G⁻¹=A⁻¹*(A⁻¹)ᴴ := by
    apply Matrix.inv_eq_right_inv
    have hAA : A*A⁻¹=1 := Matrix.mul_nonsing_inv _ hA
    have hAdj : Aᴴ*(A⁻¹)ᴴ=1 := by
      have h := congrArg Matrix.conjTranspose (Matrix.nonsing_inv_mul A hA)
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using h
    change Aᴴ*A*(A⁻¹*(A⁻¹)ᴴ)=1
    calc
      _ = Aᴴ*(A*A⁻¹)*(A⁻¹)ᴴ := by noncomm_ring
      _ = _ := by rw [hAA,Matrix.mul_one,hAdj]
  have hD : ‖D‖≤M₀^2 := by
    rw [← hNorm D,← hDiag]
    change ‖Aᴴ*A‖≤_
    rw [Matrix.l2_opNorm_conjTranspose_mul_self,← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) hA₀ _
  have hE : ‖E‖≤K^2 := by
    rw [← hNorm E,← hInvDiag,hGI]
    have h := norm_mul_le A⁻¹ (A⁻¹)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose,← pow_two] at h
    exact h.trans (pow_le_pow_left₀ (norm_nonneg _) hAK _)
  have hUpper (i : I) : f i≤M₀^2 := by
    have h := (norm_entry_le_ginibreL2OperatorNorm D i i).trans hD
    simpa only [D,Matrix.diagonal_apply_eq,Complex.norm_real,Real.norm_of_nonneg (hPos i).le] using h
  have hLower (i : I) : (K^2)⁻¹≤f i := by
    have h := (norm_entry_le_ginibreL2OperatorNorm E i i).trans hE
    simp only [E,Matrix.diagonal_apply_eq,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hPos i).le] at h
    exact inv_le_of_inv_le₀ (hPos i) h
  let γ := (M₀^2)⁻¹
  let ρ := 1-((M₀*K)^2)⁻¹
  have hM₀ : 0<M₀ := zero_lt_one.trans_le hM
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hρ : 0≤ρ := by
    dsimp only [ρ]
    apply sub_nonneg.mpr
    exact (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hM hK))
  have hC : (1:M)-γ • G = (U:M)*(1-γ • D)*(U:M)ᴴ := by
    rw [hDiag,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,hU,Matrix.smul_mul]
  change ‖(1:M)-γ • G‖≤ρ
  rw [hC,hNorm]
  have hDiag' : (1:M)-γ • D = Matrix.diagonal (fun i ↦ ((1-γ*f i:ℝ):ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [D,h,Matrix.one_apply,Complex.real_smul]
  rw [hDiag',Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hρ).mpr
  intro i
  have hTop : γ*f i≤1 := by
    dsimp only [γ]
    rw [← div_eq_inv_mul]
    exact (div_le_one (by positivity)).mpr (hUpper i)
  have hBot : ((M₀*K)^2)⁻¹≤γ*f i := by
    rw [mul_pow,mul_inv]
    exact mul_le_mul_of_nonneg_left (hLower i) hγ.le
  rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hTop)]
  exact sub_le_sub_left hBot _

end NHBandPoisson
