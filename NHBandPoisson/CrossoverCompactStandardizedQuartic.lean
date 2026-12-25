module

public import NHBandPoisson.CrossoverCompactQuarticLipschitz
public import NHBandPoisson.CrossoverCompactFrobeniusCoordinates

/-! The ordinary compact quartic in standardized Frobenius coordinates
has the growth and difference bounds needed for filtered bridge averages. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

theorem norm_crossoverCompactFrobeniusCoordinates_le (x : V) :
    ‖crossoverCompactFrobeniusCoordinates k x‖≤(k:ℝ)^2*‖x‖ := by
  let P := crossoverCompactFrobeniusCoordinates k
  have h : ‖P x‖≤(k:ℝ)*Real.sqrt (ginibreHilbertSchmidtSq (P x)) :=
    ginibreMatrixOperatorNorm_le_hilbertSchmidt (P x)
  have hRoot : Real.sqrt (ginibreHilbertSchmidtSq (P x))≤(k:ℝ)*‖x‖ := by
    apply (Real.sqrt_le_left (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).mpr
    rw [ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates,mul_pow]
    calc
      _ ≤ ∑ _j : Fin k×Fin k,‖x‖^2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (x j),← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) _
      _ = _ := by simp [nsmul_eq_mul,pow_two]
  exact (h.trans (mul_le_mul_of_nonneg_left hRoot (Nat.cast_nonneg _))).trans_eq (by ring)

def crossoverCompactStandardizedQuartic (q : ℝ) (x : V×V) : ℝ :=
  (crossoverCompactAngularLogQuartic q
    (crossoverCompactFrobeniusCoordinates k x.1) (crossoverCompactFrobeniusCoordinates k x.2)).re

theorem continuous_crossoverCompactStandardizedQuartic (q : ℝ) :
    Continuous (crossoverCompactStandardizedQuartic (k:=k) q) := by
  unfold crossoverCompactStandardizedQuartic crossoverCompactAngularLogQuartic
    ginibreAngularDevLinear ginibreAngularDevQuadratic ginibreAngularDevCubic crossoverCompactAngularDevQuartic
  fun_prop

theorem crossoverCompactStandardizedQuartic_zero (q : ℝ) :
    crossoverCompactStandardizedQuartic (k:=k) q 0=0 := by
  simp [crossoverCompactStandardizedQuartic,crossoverCompactAngularLogQuartic,
    ginibreAngularDevLinear,ginibreAngularDevQuadratic,ginibreAngularDevCubic,crossoverCompactAngularDevQuartic]

theorem crossoverCompactStandardizedQuartic_parameter_sub (q q₀ : ℝ) (x : V×V) :
    crossoverCompactStandardizedQuartic q x-crossoverCompactStandardizedQuartic q₀ x=
      (q-q₀)*(crossoverCompactStandardizedQuartic 1 x-crossoverCompactStandardizedQuartic 0 x) := by
  simp only [crossoverCompactStandardizedQuartic,crossoverCompactAngularLogQuartic,Complex.add_re,
    Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_zero,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im]
  ring

set_option maxHeartbeats 4200000 in
theorem exists_norm_crossoverCompactStandardizedQuartic_bounds (hk : 0<k) :
    ∃ D : ℝ,0≤D ∧ ∀ q : ℝ,0≤q → q≤1 →
      (∀ x : V×V,‖crossoverCompactStandardizedQuartic q x‖≤D*‖x‖^4) ∧
      (∀ x y : V×V,|crossoverCompactStandardizedQuartic q x-crossoverCompactStandardizedQuartic q y|≤
        D*(max ‖x‖ ‖y‖)^3*‖x-y‖) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let P := crossoverCompactFrobeniusCoordinates k
  let K : ℝ := (k:ℝ)^2
  have hK : 0≤K := sq_nonneg _
  have hP (x : V) : ‖P x‖≤K*‖x‖ := norm_crossoverCompactFrobeniusCoordinates_le x
  let D := 20*(k:ℝ)*K^4
  have hD : 0≤D := by dsimp only [D]; positivity
  refine ⟨D,hD,fun q hq hq' ↦ ?_⟩
  have hDiff (x y : V×V) : |crossoverCompactStandardizedQuartic q x-crossoverCompactStandardizedQuartic q y|≤
      D*(max ‖x‖ ‖y‖)^3*‖x-y‖ := by
    let R := K*max ‖x‖ ‖y‖
    let E := K*‖x-y‖
    have hPx₁ : ‖P x.1‖≤R :=
      (hP x.1).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hK)
    have hPx₂ : ‖P x.2‖≤R :=
      (hP x.2).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) hK)
    have hPy₁ : ‖P y.1‖≤R :=
      (hP y.1).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hK)
    have hPy₂ : ‖P y.2‖≤R :=
      (hP y.2).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hK)
    have hP₁ : ‖P x.1-P y.1‖≤E := by
      rw [← map_sub]
      exact (hP _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)
    have hP₂ : ‖P x.2-P y.2‖≤E := by
      rw [← map_sub]
      exact (hP _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)
    change |(crossoverCompactAngularLogQuartic q (P x.1) (P x.2)).re-
      (crossoverCompactAngularLogQuartic q (P y.1) (P y.2)).re|≤_
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((norm_crossoverCompactAngularLogQuartic_sub_le
      hk hq hq' _ _ _ _ hPx₁ hPx₂ hPy₁ hPy₂ hP₁ hP₂).trans_eq (by dsimp only [D,R,E]; ring))
  refine ⟨fun x ↦ ?_,hDiff⟩
  have h := hDiff x 0
  rw [crossoverCompactStandardizedQuartic_zero,sub_zero,norm_zero,max_eq_left (norm_nonneg x),
    sub_zero,← Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

theorem crossoverCompactAngularLogQuartic_complex_smul (q : ℝ) (s : ℂ) (X Y : M) :
    crossoverCompactAngularLogQuartic q (s • X) (s • Y)=s^4*crossoverCompactAngularLogQuartic q X Y := by
  have ha : ginibreAngularDevLinear (s • X) (s • Y)=s • ginibreAngularDevLinear X Y := by
    simp only [ginibreAngularDevLinear,← smul_sub,smul_comm (Complex.I/3) s]
  have hb : ginibreAngularDevQuadratic (s • X) (s • Y)=s^2 • ginibreAngularDevQuadratic X Y := by
    simp only [ginibreAngularDevQuadratic,smul_pow,← smul_add,smul_comm (-(1/6:ℂ)) (s^2)]
  have hc : ginibreAngularDevCubic (s • X) (s • Y)=s^3 • ginibreAngularDevCubic X Y := by
    simp only [ginibreAngularDevCubic,smul_pow,← smul_sub,smul_comm (-(Complex.I/18)) (s^3)]
  have hd : crossoverCompactAngularDevQuartic (s • X) (s • Y)=s^4 • crossoverCompactAngularDevQuartic X Y := by
    simp only [crossoverCompactAngularDevQuartic,smul_pow,← smul_add,smul_comm (1/72:ℂ) (s^4)]
  simp only [crossoverCompactAngularLogQuartic,ha,hb,hc,hd,smul_pow,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul]
  ring

theorem crossoverCompactAngularLogQuartic_real_smul (q s : ℝ) (X Y : M) :
    crossoverCompactAngularLogQuartic q (s • X) (s • Y)=(s^4:ℝ)*crossoverCompactAngularLogQuartic q X Y := by
  have h (Z : M) : s • Z=(s:ℂ) • Z := by
    ext i j
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [h X,h Y,crossoverCompactAngularLogQuartic_complex_smul,Complex.ofReal_pow]

end NHBandPoisson
