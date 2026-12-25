module

public import NHBandPoisson.GinibreAngularHessianFactor
public import NHBandPoisson.QuadraticRingGaussianInnovation
public import Mathlib.Algebra.Ring.GeomSum

/-! An exact first-order filter factors the scalar cyclic precision.
Its inverse has geometrically decaying coefficients uniformly in
the bulk parameter. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def crossoverScalarARScale (q : ℝ) : ℝ :=
  (2-q+Real.sqrt ((2-q)^2-(1-2*q)^2))/9

def crossoverScalarARParameter (q : ℝ) : ℝ :=
  -(1-2*q)/(9*crossoverScalarARScale q)

theorem crossoverScalarAR_coefficients {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) :
    let b := crossoverScalarARScale q
    let r := crossoverScalarARParameter q
    1/9 ≤ b ∧ |r| ≤ 1-δ/2 ∧
      b*(1+r^2) = 2*(2-q)/9 ∧ -(b*r) = (1-2*q)/9 := by
  intro b r
  let x := 2-q
  let y := 1-2*q
  let s := Real.sqrt (x^2-y^2)
  have hx : 1 ≤ x := by unfold x; linarith only [hbulk,hδ]
  have hxy : |y| ≤ x-δ := by
    unfold x y
    apply abs_le.mpr
    constructor <;> linarith only [hq,hδ.le,hδ₁,hbulk]
  have hs₀ : 0 ≤ x^2-y^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) (hxy.trans (sub_le_self _ hδ.le)) 2
    rw [sq_abs] at h
    exact sub_nonneg.mpr h
  have hs₂ : s^2 = x^2-y^2 := Real.sq_sqrt hs₀
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hb₀ : 1/9 ≤ b := by
    change 1/9 ≤ (x+s)/9
    linarith only [hx,hs]
  have hb : 0 < b := (by norm_num : (0:ℝ)<1/9).trans_le hb₀
  have hr : |r| ≤ 1-δ/2 := by
    change |(-y)/(9*b)| ≤ 1-δ/2
    rw [abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 9*b),div_le_iff₀ (by positivity : 0<9*b)]
    refine hxy.trans ?_
    have hxs : x ≤ 9*b := by change x ≤ 9*((x+s)/9); linarith only [hs]
    have hd : 0 ≤ 1-δ/2 := by linarith only [hδ₁]
    have h := mul_le_mul_of_nonneg_left hxs hd
    have hx₂ : x ≤ 2 := by unfold x; linarith only [hq]
    exact (by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hx₂)] :
      x-δ ≤ (1-δ/2)*x).trans h
  have hOff : -(b*r) = y/9 := by
    change -(b*((-y)/(9*b))) = y/9
    field_simp
  have hDiag : b*(1+r^2) = 2*x/9 := by
    have he : (x+s)^2+y^2=2*x*(x+s) := by nlinarith only [hs₂]
    have hB : b=(x+s)/9 := rfl
    have hR : r=(-y)/(x+s) := by
      change (-y)/(9*b) = _
      rw [hB]
      ring_nf
    rw [hR,hB]
    field_simp
    nlinarith only [he]
  exact ⟨hb₀,hr,hDiag,hOff⟩

theorem continuous_crossoverScalarARScale : Continuous crossoverScalarARScale := by
  unfold crossoverScalarARScale
  fun_prop

theorem continuousAt_crossoverScalarARParameter {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) : ContinuousAt crossoverScalarARParameter q := by
  have hb := (crossoverScalarAR_coefficients hq hδ hδ₁ hbulk).1
  unfold crossoverScalarARParameter
  apply ContinuousAt.div (by fun_prop)
    ((continuous_const.mul continuous_crossoverScalarARScale).continuousAt)
  exact mul_ne_zero (by norm_num) (ne_of_gt ((by norm_num : (0:ℝ)<1/9).trans_le hb))

theorem crossoverScalarAR_zeroMode {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) :
    crossoverScalarARScale q * (1-crossoverScalarARParameter q)^2 = 2*(1-q)/3 := by
  obtain ⟨_,_,hd,hb⟩ := crossoverScalarAR_coefficients hq hδ hδ₁ hbulk
  nlinarith only [hd,hb]

theorem crossoverScalarAR_innovation_covariance {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) (hW : 0 < W) (n : ℕ) :
    let T := cyclicGaussianInnovationMatrix (crossoverScalarARScale q) (crossoverScalarARParameter q) W n
    T*Tᴴ = W⁻¹ • (flatScorePrecision q n)⁻¹ := by
  intro T
  obtain ⟨hβ,hρ,hd,hb⟩ := crossoverScalarAR_coefficients hq hδ hδ₁ hbulk
  refine cyclicGaussianInnovationMatrix_covariance
    ((by norm_num : (0:ℝ)<1/9).trans_le hβ) hW
    (hρ.trans_lt (sub_lt_self _ (half_pos hδ))) ?_ ?_ n
  · linarith only [hd]
  · linarith only [hb]

theorem ginibreCyclicShiftMatrix_pow_cycle {n : ℕ} (hn : 2 ≤ n) :
    (ginibreCyclicShiftMatrix n)^n=1 := by
  have hOrder : orderOf (finRotate n)=n := by
    rw [(isCycle_finRotate_of_le hn).orderOf,support_finRotate_of_le hn,
      Finset.card_univ,Fintype.card_fin]
  have hPow := pow_orderOf_eq_one (finRotate n)
  rw [hOrder] at hPow
  change (Matrix.permMatrixHom (R:=ℝ) (finRotate n))^n=1
  rw [← map_pow,hPow,map_one]

theorem inv_crossoverCyclicARFilter {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : |r|<1) :
    (cyclicInnovationMatrix r n)⁻¹ =
      (1-r^n)⁻¹ • ∑ j ∈ Finset.range n, r^j • (ginibreCyclicShiftMatrix n)^j := by
  let S := ginibreCyclicShiftMatrix n
  let X : Matrix (Fin n) (Fin n) ℝ := r • S
  have h₁ : |r^n|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hr (by omega)
  have hC : 0<1-r^n := sub_pos.mpr ((le_abs_self _).trans_lt h₁)
  have hX : X^n=(r^n) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    unfold X
    rw [smul_pow,ginibreCyclicShiftMatrix_pow_cycle hn]
  change (1-X)⁻¹=(1-r^n)⁻¹ • ∑ j ∈ Finset.range n, r^j • S^j
  apply Matrix.inv_eq_right_inv
  simp_rw [← smul_pow,← show X=r • S from rfl]
  have hSub : (1 : Matrix (Fin n) (Fin n) ℝ)-(r^n) • 1 = (1-r^n) • 1 := by
    simp only [sub_smul,one_smul]
  rw [Matrix.mul_smul,mul_neg_geom_sum,hX,hSub,smul_smul,inv_mul_cancel₀ hC.ne',one_smul]

def crossoverScalarARWeight (q : ℝ) (n j : ℕ) : ℝ :=
  (Real.sqrt (crossoverScalarARScale q))⁻¹ *
    (1-(crossoverScalarARParameter q)^n)⁻¹ * (crossoverScalarARParameter q)^j

theorem crossoverScalarAR_innovation_eq_filter {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) {n : ℕ} (hn : 2 ≤ n) :
    cyclicGaussianInnovationMatrix (crossoverScalarARScale q) (crossoverScalarARParameter q) 1 n =
      ∑ j ∈ Finset.range n, crossoverScalarARWeight q n j • (ginibreCyclicShiftMatrix n)^j := by
  have hr := (crossoverScalarAR_coefficients hq hδ hδ₁ hbulk).2.1
  have hr' : |crossoverScalarARParameter q|<1 := hr.trans_lt (sub_lt_self _ (half_pos hδ))
  unfold cyclicGaussianInnovationMatrix crossoverScalarARWeight
  rw [one_mul,inv_crossoverCyclicARFilter hn hr',smul_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _

/-- Every coefficient of the periodized innovation filter has a
uniform geometric bound, including at the periodic boundary. -/
theorem abs_crossoverScalarARWeight_le {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    |crossoverScalarARWeight q n j| ≤ (6/δ)*(1-δ/2)^j := by
  let b := crossoverScalarARScale q
  let r := crossoverScalarARParameter q
  obtain ⟨hb,hr,_,_⟩ := crossoverScalarAR_coefficients hq hδ hδ₁ hbulk
  have hb₀ : 0 < b := (by norm_num : (0:ℝ)<1/9).trans_le hb
  have hS : 1/3 ≤ Real.sqrt b := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤1/3)]
    exact Real.sqrt_le_sqrt (by norm_num; exact hb)
  have hB : (Real.sqrt b)⁻¹ ≤ 3 := by
    simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/3) hS
  have hr₁ : |r| ≤ 1 := hr.trans (sub_le_self _ (half_pos hδ).le)
  have hrₙ : r^n ≤ 1-δ/2 := by
    have h : |r|^n ≤ |r| := by
      exact pow_le_pow_of_le_one (abs_nonneg _) hr₁ (show 1≤n by omega) |>.trans_eq (pow_one _)
    exact (le_abs_self _).trans (by rw [abs_pow]; exact h.trans hr)
  have hD : δ/2 ≤ 1-r^n := by linarith only [hrₙ]
  have hDen : 0 < 1-r^n := (half_pos hδ).trans_le hD
  have hInv : (1-r^n)⁻¹ ≤ 2/δ :=
    (inv_anti₀ (half_pos hδ) hD).trans_eq (by field_simp)
  change |(Real.sqrt b)⁻¹*(1-r^n)⁻¹*r^j| ≤ _
  rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg b)),
    abs_of_nonneg (inv_nonneg.mpr hDen.le),abs_pow]
  refine (mul_le_mul (mul_le_mul hB hInv (inv_nonneg.mpr hDen.le) (by norm_num))
    (pow_le_pow_left₀ (abs_nonneg _) hr j) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem sum_abs_crossoverScalarARWeight_tail_le {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    (∑ j ∈ Finset.Ico m n, |crossoverScalarARWeight q n j|) ≤
      (12/δ^2)*(1-δ/2)^m := by
  let r := 1-δ/2
  have hr : 0 ≤ r := by unfold r; linarith only [hδ₁]
  have hr' : 0 < 1-r := by unfold r; linarith only [hδ]
  have hSum : (∑ j ∈ Finset.Ico m n, r^j) ≤ r^m/(1-r) := by
    apply (le_div_iff₀ hr').mpr
    rw [geom_sum_Ico_mul_neg _ hm]
    exact sub_le_self _ (pow_nonneg hr _)
  calc
    _ ≤ ∑ j ∈ Finset.Ico m n, (6/δ)*r^j :=
      Finset.sum_le_sum fun j _ ↦ abs_crossoverScalarARWeight_le hq hδ hδ₁ hbulk hn j
    _ ≤ (6/δ)*(r^m/(1-r)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by
      change (6/δ)*(r^m/(1-(1-δ/2))) = (12/δ^2)*r^m
      have he : 1-(1-δ/2)=δ/2 := by ring
      rw [he]
      field_simp
      ring

end NHBandPoisson
