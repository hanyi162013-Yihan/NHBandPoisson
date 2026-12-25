module

public import NHBandPoisson.RingMassGeometricDeficit
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Symmetrization factors the interpolation deficit into two first
differences of the exponential. This gives a uniform expansion on
bounded scaled log increments. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def symmetricGeometricMassDeficit (x y : ℝ) (θ : unitInterval) : ℝ :=
  (x+y-(weightedGeometricMass x y θ+
    weightedGeometricMass x y (unitIntervalRingCellComplement θ)))/2

theorem symmetricGeometricMassDeficit_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (θ : unitInterval) : 0 ≤ symmetricGeometricMassDeficit x y θ := by
  have h₁ := exp_weighted_log_le_arithmetic hx hy θ
  have h₂ := exp_weighted_log_le_arithmetic hx hy (unitIntervalRingCellComplement θ)
  change weightedGeometricMass x y θ ≤ (1-(θ:ℝ))*x+(θ:ℝ)*y at h₁
  change weightedGeometricMass x y (unitIntervalRingCellComplement θ) ≤
      (1-(1-(θ:ℝ)))*x+(1-(θ:ℝ))*y at h₂
  unfold symmetricGeometricMassDeficit
  linarith only [h₁,h₂]

theorem symmetricGeometricMassDeficit_le_sqrt_sub_sq {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (θ : unitInterval) :
    symmetricGeometricMassDeficit x y θ ≤ (Real.sqrt y-Real.sqrt x)^2/2 := by
  have h := weightedGeometricMass_add_unitIntervalRingCellComplement_ge hx hy θ
  rw [show (Real.sqrt x-Real.sqrt y)^2 = (Real.sqrt y-Real.sqrt x)^2 by ring] at h
  unfold symmetricGeometricMassDeficit
  linarith only [h]

theorem symmetricGeometricMassDeficit_factor {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (θ : unitInterval) :
    let u := Real.log y-Real.log x
    symmetricGeometricMassDeficit x y θ =
      (x/2)*(Real.exp ((θ:ℝ)*u)-1)*(Real.exp ((1-(θ:ℝ))*u)-1) := by
  intro u
  let b := (θ:ℝ)
  have h₁ : weightedGeometricMass x y θ = x*Real.exp (b*u) := by
    unfold weightedGeometricMass
    conv_rhs => rw [← Real.exp_log hx,← Real.exp_add]
    congr 1
    dsimp [b,u]
    ring
  have h₂ : weightedGeometricMass x y (unitIntervalRingCellComplement θ) =
      x*Real.exp ((1-b)*u) := by
    unfold weightedGeometricMass unitIntervalRingCellComplement
    change Real.exp ((1-(1-b))*Real.log x+(1-b)*Real.log y) = x*Real.exp ((1-b)*u)
    conv_rhs => rw [← Real.exp_log hx,← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  have hProd : Real.exp (b*u)*Real.exp ((1-b)*u) = Real.exp u := by
    rw [← Real.exp_add,show b*u+(1-b)*u = u by ring]
  have hy' : y = x*Real.exp u := by
    unfold u
    rw [Real.exp_sub,Real.exp_log hx,Real.exp_log hy]
    field_simp [hx.ne']
  unfold symmetricGeometricMassDeficit
  rw [h₁,h₂]
  linear_combination (1/2:ℝ)*hy' - (x/2)*hProd

def scaledExpFirstDifference (c a z : ℝ) : ℝ :=
  c*(Real.exp (a*z/c)-1)

theorem abs_scaledExpFirstDifference_sub_le {c a z R : ℝ} (hc : 0 < c)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : |z| ≤ R) (hR : R ≤ c) :
    |scaledExpFirstDifference c a z-a*z| ≤ R^2/c := by
  let v := a*z/c
  have hv : |v| ≤ R/c := by
    unfold v
    rw [abs_div,abs_of_pos hc,abs_mul,abs_of_nonneg ha]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg z) ha').trans hz) hc.le
  have hv₁ : |v| ≤ 1 := hv.trans ((div_le_iff₀ hc).mpr (by simpa only [one_mul] using hR))
  have h := Real.abs_exp_sub_one_sub_id_le hv₁
  have he : scaledExpFirstDifference c a z-a*z = c*(Real.exp v-1-v) := by
    unfold scaledExpFirstDifference v
    field_simp [hc.ne']
  rw [he,abs_mul,abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left h hc.le).trans ?_
  have hSq : v^2 ≤ (R/c)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  refine (mul_le_mul_of_nonneg_left hSq hc.le).trans_eq ?_
  field_simp [hc.ne']

theorem abs_scaledExpFirstDifference_le {c a z R : ℝ} (hc : 0 < c)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : |z| ≤ R) (hR : R ≤ c) :
    |scaledExpFirstDifference c a z| ≤ 2*R := by
  have hR₀ : 0 ≤ R := (abs_nonneg z).trans hz
  have h₁ : |a*z| ≤ R := by
    rw [abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hz
  have h₂ : R^2/c ≤ R := (div_le_iff₀ hc).mpr (by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hR hR₀)
  have he : scaledExpFirstDifference c a z = (scaledExpFirstDifference c a z-a*z)+a*z := by ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_scaledExpFirstDifference_sub_le hc ha ha' hz hR).trans h₂)
    h₁).trans_eq (by ring))

theorem abs_scaled_symmetricGeometricMassDeficit_error_le
    {x y c R : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (θ : unitInterval) (hz : |c*(Real.log y-Real.log x)| ≤ R) (hR : R ≤ c) :
    let z := c*(Real.log y-Real.log x)
    |c^2*symmetricGeometricMassDeficit x y θ-
      x*((θ:ℝ)*(1-(θ:ℝ))/2)*z^2| ≤ x*((3/2)*R^3/c) := by
  intro z
  let a := (θ:ℝ)
  let b := 1-a
  let A := scaledExpFirstDifference c a z
  let B := scaledExpFirstDifference c b z
  have ha : 0 ≤ a := θ.2.1
  have ha' : a ≤ 1 := θ.2.2
  have hb : 0 ≤ b := sub_nonneg.mpr ha'
  have hb' : b ≤ 1 := sub_le_self _ ha
  have he : c^2*symmetricGeometricMassDeficit x y θ = (x/2)*(A*B) := by
    rw [symmetricGeometricMassDeficit_factor hx hy θ]
    have hA : a*z/c = a*(Real.log y-Real.log x) := by
      unfold z
      field_simp [hc.ne']
    have hB : b*z/c = b*(Real.log y-Real.log x) := by
      unfold z
      field_simp [hc.ne']
    unfold A B scaledExpFirstDifference
    rw [hA,hB]
    change c^2*((x/2)*(Real.exp (a*(Real.log y-Real.log x))-1)*
      (Real.exp (b*(Real.log y-Real.log x))-1)) =
        x/2*(c*(Real.exp (a*(Real.log y-Real.log x))-1)*(c*(Real.exp (b*(Real.log y-Real.log x))-1)))
    ring
  rw [he]
  change |(x/2)*(A*B)-x*(a*b/2)*z^2| ≤ _
  rw [show (x/2)*(A*B)-x*(a*b/2)*z^2 = (x/2)*((A-a*z)*B+(a*z)*(B-b*z)) by ring,
    abs_mul,abs_of_pos (half_pos hx)]
  have hA := abs_scaledExpFirstDifference_sub_le hc ha ha' hz hR
  have hB := abs_scaledExpFirstDifference_sub_le hc hb hb' hz hR
  have hBB := abs_scaledExpFirstDifference_le hc hb hb' hz hR
  have hAz : |a*z| ≤ R := by
    rw [abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hz
  have hErr : |(A-a*z)*B+(a*z)*(B-b*z)| ≤ (R^2/c)*(2*R)+R*(R^2/c) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hA hBB (abs_nonneg _) (by positivity))
      (mul_le_mul hAz hB (abs_nonneg _) ((abs_nonneg z).trans hz))
  exact (mul_le_mul_of_nonneg_left hErr (half_pos hx).le).trans_eq (by ring)

end NHBandPoisson
