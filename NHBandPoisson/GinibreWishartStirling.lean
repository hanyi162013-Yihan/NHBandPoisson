module

public import NHBandPoisson.ComplexWishartConeDensity
public import NHBandPoisson.GinibreFlatNormalizationStirling
public import NHBandPoisson.CenteredExponentialFifthMoment

/-! Multivariate Wishart normalization in the width parameter, with a uniform Stirling error. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

private theorem log_complexWishartSquareDensityConstant (k : ℕ) :
    Real.log (complexWishartSquareDensityConstant k).toReal =
      -(k:ℝ)*((k:ℝ)-1)/2*Real.log Real.pi-ginibreFlatLogFactorialConstant k := by
  induction k with
  | zero => simp [complexWishartSquareDensityConstant,ginibreFlatLogFactorialConstant]
  | succ k ih =>
    have hK : 0 < (complexWishartSquareDensityConstant k).toReal :=
      ENNReal.toReal_pos (complexWishartSquareDensityConstant_ne_zero k)
        (complexWishartSquareDensityConstant_ne_top k)
    rw [complexWishartSquareDensityConstant,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity),
      Real.log_mul (by positivity) hK.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_inv,Real.log_pow,Real.log_inv,ih,Nat.cast_succ]
    unfold ginibreFlatLogFactorialConstant
    rw [Finset.sum_range_succ]
    ring

private theorem complexWishartDeterminantTiltMass_toReal (k p : ℕ) :
    (complexWishartDeterminantTiltMass k p).toReal = ginibreFlatFactorialMoment p k := by
  unfold complexWishartDeterminantTiltMass ginibreFlatFactorialMoment
  rw [ENNReal.toReal_prod]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,add_comm p]

def ginibreWishartLogConstant (k : ℕ) : ℝ :=
  (k:ℝ)*Real.log (2*Real.pi)/2+(k:ℝ)*((k:ℝ)-1)/2*Real.log Real.pi

def ginibreWishartLogWidthError (k p : ℕ) : ℝ :=
  let W := ((k+p:ℕ):ℝ)
  ginibreFlatLogFactorialError p k + (k:ℝ)^2 +
    ((k:ℝ)*W-(k:ℝ)^2/2)*Real.log (1-(k:ℝ)/W)

theorem log_complexWishartDensityConstant_inv {k p : ℕ} (hp : 0<p) :
    Real.log ((complexWishartDensityConstant k p)⁻¹).toReal =
      ((k:ℝ)*((k+p:ℕ):ℝ)-(k:ℝ)^2/2)*Real.log ((k+p:ℕ):ℝ) -
        (k:ℝ)*((k+p:ℕ):ℝ)+ginibreWishartLogConstant k+ginibreWishartLogWidthError k p := by
  have hK : 0 < (complexWishartSquareDensityConstant k).toReal :=
    ENNReal.toReal_pos (complexWishartSquareDensityConstant_ne_zero k)
      (complexWishartSquareDensityConstant_ne_top k)
  have hP : 0 < (p:ℝ) := by exact_mod_cast hp
  have hW : 0 < ((k+p:ℕ):ℝ) := by positivity
  have hLog : Real.log (1-(k:ℝ)/((k+p:ℕ):ℝ)) =
      Real.log (p:ℝ)-Real.log ((k+p:ℕ):ℝ) := by
    rw [show 1-(k:ℝ)/((k+p:ℕ):ℝ)=(p:ℝ)/((k+p:ℕ):ℝ) by
      push_cast; field_simp; ring,Real.log_div hP.ne' hW.ne']
  rw [ENNReal.toReal_inv,Real.log_inv,complexWishartDensityConstant,ENNReal.toReal_div,
    complexWishartDeterminantTiltMass_toReal,Real.log_div hK.ne' (ginibreFlatFactorialMoment_pos p k).ne',
    log_complexWishartSquareDensityConstant,log_ginibreFlatFactorialMoment hp]
  unfold ginibreWishartLogConstant ginibreWishartLogWidthError
  dsimp only
  rw [hLog]
  push_cast
  ring

theorem abs_ginibreWishartLogWidthError_le {k p : ℕ} (hp : 0<p) (hk : k≤p) :
    |ginibreWishartLogWidthError k p| ≤ 5*(k:ℝ)*((k:ℝ)^2+1)/((k+p:ℕ):ℝ) := by
  let a := (k:ℝ)
  let b := (p:ℝ)
  let W := ((k+p:ℕ):ℝ)
  let t := a/W
  let D := a*W-a^2/2
  let E := ginibreFlatLogFactorialError p k
  have ha : 0≤a := by positivity
  have hb : 0<b := by dsimp [b]; exact_mod_cast hp
  have hab : a≤b := by dsimp [a,b]; exact_mod_cast hk
  have hW₀ : W=a+b := by simp [W,a,b]
  have hW : 0<W := by rw [hW₀]; positivity
  have ht : 0≤t := div_nonneg ha hW.le
  have ht' : t≤1/2 := (div_le_iff₀ hW).mpr (by rw [hW₀]; linarith)
  have hD : 0≤D := by
    unfold D
    nlinarith only [mul_nonneg ha (show 0≤W-a/2 by rw [hW₀]; linarith)]
  have hD' : D≤a*W := sub_le_self _ (by positivity)
  have hI : |Real.log (1-t)+t|≤2*t^2 :=
    abs_log_one_sub_add_le_two_sq (by rwa [abs_of_nonneg ht])
  have hS : a^2-D*t=a^3/(2*W) := by unfold D t; field_simp; ring
  have hE : |E|≤2*(a*(a^2+1))/W := by
    obtain ⟨hE₀,hE₁⟩ := ginibreFlatLogFactorialError_bounds hp k
    change 0≤E at hE₀
    rw [abs_of_nonneg hE₀]
    refine hE₁.trans ?_
    change a*(a^2+1)/b ≤ 2*(a*(a^2+1))/W
    rw [show 2*(a*(a^2+1))/W=a*(a^2+1)/(W/2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [hW₀]; linarith)
  change |E+a^2+D*Real.log (1-t)|≤5*a*(a^2+1)/W
  rw [show E+a^2+D*Real.log (1-t)=E+(a^2-D*t+D*(Real.log (1-t)+t)) by ring,hS]
  refine (abs_add_le _ _).trans ((add_le_add hE (abs_add_le _ _)).trans ?_)
  rw [abs_of_nonneg (by positivity : 0≤a^3/(2*W)),abs_mul,abs_of_nonneg hD]
  calc
    _ ≤ 2*(a*(a^2+1))/W+(a^3/(2*W)+(a*W)*(2*t^2)) := by gcongr
    _ = ((9/2)*a^3+2*a)/W := by
      unfold t
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [pow_nonneg ha 3]) hW.le

end NHBandPoisson
