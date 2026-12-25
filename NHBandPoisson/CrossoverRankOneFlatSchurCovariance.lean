module

public import NHBandPoisson.CrossoverScalarLagQuadraticLimit
public import NHBandPoisson.GinibreFramePinnedTangentHessian
public import NHBandPoisson.GinibreFlatEdgeSchur

/-! The flat edge Schur inverse is the unpinned scalar reference covariance
times the bulk radial factor. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Topology ComplexConjugate

namespace NHBandPoisson

theorem crossoverRankOneFlatEdgeSchur_eq_precision (n : ℕ) {q : ℝ} (hq : q≠1) :
    (1-q) • ginibreFlatEdgeSchur n q=(flatScorePrecision q n).map Complex.ofReal := by
  have hS : (ginibreCyclicShiftMatrix n).map Complex.ofReal=(ginibreForwardShiftComplex n).transpose := by
    rw [ginibreCyclicShiftMatrix,ginibreForwardShiftComplex,Matrix.transpose_permMatrix]
    ext i j
    simp [Equiv.Perm.permMatrix]
    split_ifs <;> simp
  have hT : ((ginibreCyclicShiftMatrix n).transpose).map Complex.ofReal=ginibreForwardShiftComplex n := by
    change ((ginibreCyclicShiftMatrix n).map Complex.ofReal).transpose=_
    rw [hS,Matrix.transpose_transpose]
  have hP : (ginibreCycleAveragingMatrix n).map Complex.ofReal=ginibreCycleAveragingComplex n := by
    unfold ginibreCycleAveragingMatrix ginibreCycleAveragingComplex
    ext i j
    have hS' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hS
    have hT' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hT
    simp only [Matrix.map_apply] at hS' hT'
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
      hS',hT']
    have hOne : ((1:Matrix (Fin n) (Fin n) ℝ) i j:ℂ)=(1:Matrix (Fin n) (Fin n) ℂ) i j := by
      simp [Matrix.one_apply]
      split_ifs <;> simp
    rw [hOne,add_right_comm]
  rw [flatScorePrecision_eq_cycleAverage,ginibreFlatEdgeSchur,ginibreFlatEdgeTheta_gram,ginibreFlatEdgeKernel]
  ext i j
  have hP' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hP
  simp only [Matrix.map_apply] at hP'
  have hOne : ((1:Matrix (Fin n) (Fin n) ℝ) i j:ℂ)=(1:Matrix (Fin n) (Fin n) ℂ) i j := by
    simp [Matrix.one_apply]
    split_ifs <;> simp
  simp only [Matrix.map_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Complex.real_smul,
    smul_eq_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_ofNat,hP',hOne]
  have hQ : (1:ℂ)-(q:ℂ)≠0 := sub_ne_zero.mpr (Ne.symm (Complex.ofReal_injective.ne hq))
  field_simp [hQ]
  ring

theorem crossoverRankOneFlatEdgeSchur_inv_eq_covariance (n : ℕ)
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) :
    (ginibreFlatEdgeSchur n q)⁻¹=(1-q) • ((flatScorePrecision q n)⁻¹).map Complex.ofReal := by
  have hq₁ : q<1 := by linarith
  have hP := crossoverRankOneFlatEdgeSchur_eq_precision n hq₁.ne
  have hInv : IsUnit (flatScorePrecision q n).det := by
    exact (Matrix.isUnit_iff_isUnit_det _).mp (posDef_flatScorePrecision hq hδ hδ₁ hBulk n).isUnit
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul,← Matrix.smul_mul,hP]
  have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map Complex.ofReal)
    (Matrix.mul_nonsing_inv _ hInv)
  change ((flatScorePrecision q n)*(flatScorePrecision q n)⁻¹).map Complex.ofRealHom=
    (1:Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom at hm
  rw [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)] at hm
  exact hm

theorem crossoverScalarAR_innovation_entry {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    {n : ℕ} [NeZero n] (hn : 2≤n) (i j : Fin n) :
    cyclicGaussianInnovationMatrix (crossoverScalarARScale q) (crossoverScalarARParameter q) 1 n i j=
      crossoverScalarARWeight q n (i-j).val := by
  let e := (finRotate n).symm
  let w := crossoverScalarARWeight q n
  have h := congrFun (crossoverScalarAR_innovation_mulVec_eq_filtered hq hδ hδ₁ hBulk hn
    (Pi.single j (1:ℝ))) i
  rw [Matrix.mulVec_single_one] at h
  change _=crossoverFilteredInnovation e (Finset.range n) w (Pi.single j 1) i at h
  unfold crossoverFilteredInnovation at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  have he (k : Fin n) : (e^k.val) i=j ↔ k=i-j := by
    change ((finRotate n).symm^k.val) i=j ↔ _
    rw [finRotate_symm_pow_apply_sub_cast,show Fin.ofNat n k.val=k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]
    constructor
    · intro hk; rw [← hk]; abel
    · intro hk; rw [hk]; abel
  simpa only [Matrix.col_apply,w,Pi.single_apply,he,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

theorem crossoverRankOneFlatEdgeSchur_inv_apply_lag {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    {n : ℕ} [NeZero n] (hn : 2≤n) (i : Fin n) (k : ℕ) :
    (ginibreFlatEdgeSchur n q)⁻¹ (i-Fin.ofNat n k) i =
      (((1-q)*crossoverScalarFilterLagCovariance n (crossoverScalarARWeight q n) k:ℝ):ℂ) := by
  let T := cyclicGaussianInnovationMatrix (crossoverScalarARScale q) (crossoverScalarARParameter q) 1 n
  have hT := crossoverScalarAR_innovation_covariance hq hδ hδ₁ hBulk (by norm_num : (0:ℝ)<1) n
  change T*Tᴴ=(1:ℝ)⁻¹ • (flatScorePrecision q n)⁻¹ at hT
  rw [inv_one,one_smul] at hT
  rw [crossoverRankOneFlatEdgeSchur_inv_eq_covariance n hq hδ hδ₁ hBulk,← hT]
  simp only [Matrix.smul_apply,Matrix.map_apply,Complex.real_smul,← Complex.ofReal_mul]
  congr 2
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial,T,crossoverScalarAR_innovation_entry hq hδ hδ₁ hBulk hn]
  have hC := integral_crossoverFilteredScalar_lag (crossoverScalarARWeight q n) i k
  dsimp only at hC
  rw [integral_crossoverFilteredScalar_mul,crossoverScalarFilterDual_covariance,
    finRotate_symm_pow_apply_sub_cast] at hC
  exact hC

theorem crossoverRankOneFlatEdgeSchur_inv_symmetric (n : ℕ)
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (i j : Fin n) :
    (ginibreFlatEdgeSchur n q)⁻¹ i j=(ginibreFlatEdgeSchur n q)⁻¹ j i := by
  let H := flatScorePrecision q n
  have hH : Hᵀ=H := (Matrix.isHermitian_iff_isSymm.mp
    (posDef_flatScorePrecision hq hδ hδ₁ hBulk n).isHermitian).eq
  have hSym : (H⁻¹)ᵀ=H⁻¹ := by rw [Matrix.transpose_nonsing_inv,hH]
  rw [crossoverRankOneFlatEdgeSchur_inv_eq_covariance n hq hδ hδ₁ hBulk]
  simp only [Matrix.smul_apply,Matrix.map_apply]
  exact congrArg ((1-q) • (Complex.ofReal ·)) (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hSym)

open scoped Fin.IntCast Fin.NatCast Fin.CommRing in
theorem crossoverRankOneFlatEdgeSchur_inv_apply_int_lag {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    {n : ℕ} [NeZero n] (hn : 2≤n) (i : Fin n) (k : ℤ) :
    (ginibreFlatEdgeSchur n q)⁻¹ (i+(Int.cast k : Fin n)) i =
      (((1-q)*crossoverScalarFilterLagCovariance n (crossoverScalarARWeight q n) k.natAbs:ℝ):ℂ) := by
  cases k with
  | ofNat k =>
    have h := crossoverRankOneFlatEdgeSchur_inv_apply_lag hq hδ hδ₁ hBulk hn (i+Fin.ofNat n k) k
    rw [add_sub_cancel_right] at h
    rw [crossoverRankOneFlatEdgeSchur_inv_symmetric n hq hδ hδ₁ hBulk]
    exact h
  | negSucc k =>
    change (ginibreFlatEdgeSchur n q)⁻¹ (i+(-Fin.ofNat n (k+1))) i=_
    rw [← sub_eq_add_neg]
    exact crossoverRankOneFlatEdgeSchur_inv_apply_lag hq hδ hδ₁ hBulk hn i (k+1)

def crossoverRankOneInfiniteFlatEdgeInverse (q : ℝ) (k : ℤ) : ℂ :=
  (((1-q)*((crossoverScalarARParameter q)^k.natAbs*crossoverScalarInfiniteVariance q):ℝ):ℂ)

open scoped Fin.IntCast Fin.NatCast Fin.CommRing in
theorem tendsto_crossoverRankOneFlatEdgeSchur_inv_int_lag
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (i : (n : ℕ) → Fin (l n+1)) (k : ℤ) :
    Tendsto (fun n ↦ (ginibreFlatEdgeSchur (l n+1) (q n))⁻¹ (i n+(Int.cast k : Fin (l n+1))) (i n))
      atTop (𝓝 (crossoverRankOneInfiniteFlatEdgeInverse q₀ k)) := by
  have hLag := tendsto_crossoverScalarAR_lag_covariance hδ hδ₁ h₀ h₀' q hq hBulk l hl k.natAbs
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hq.const_sub 1).mul hLag)
  refine h.congr' ?_
  filter_upwards [hBulk,(tendsto_atTop.1 hl) 1] with n hB hN
  exact (crossoverRankOneFlatEdgeSchur_inv_apply_int_lag hB.1 hδ hδ₁ hB.2 (by omega) (i n) k).symm

end NHBandPoisson
