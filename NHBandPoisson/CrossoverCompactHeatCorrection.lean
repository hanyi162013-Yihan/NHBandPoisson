module

public import NHBandPoisson.GinibreMatrixHeatLocalLog

/-! The compact heat logarithm has an explicit time correction and
an explicit quadratic eigenangle correction, including at collisions. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem abs_ginibre_sinc_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.sinc x-(1-x^2/6)| ≤ Real.exp (1/2)*x^4 := by
  by_cases hz : x=0
  · simp [hz]
  let z : ℂ := (x:ℂ)*Complex.I
  let P : ℂ := ∑ m ∈ Finset.range 5, z^m/(m.factorial:ℂ)
  have hI₃ : Complex.I^3 = -Complex.I := by
    rw [pow_succ,Complex.I_sq,neg_one_mul]
  have hI₄ : Complex.I^4 = 1 := by
    rw [pow_succ,hI₃,neg_mul,Complex.I_mul_I,neg_neg]
  have him : P.im = x-x^3/6 := by
    dsimp only [P,z]
    norm_num [Finset.sum_range_succ,mul_pow,Complex.I_sq,hI₃,hI₄,Complex.mul_im,
      Complex.add_im,Complex.div_re,Complex.div_im]
    simp only [← Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_re,neg_zero,zero_div,
      add_zero,sub_eq_add_neg,neg_div]
  have h := Complex.abs_im_le_norm (Complex.exp z-P)
  rw [Complex.sub_im,him,Complex.exp_im] at h
  have hzr : z.re=0 := by simp [z,Complex.mul_re]
  have hzi : z.im=x := by simp [z,Complex.mul_im]
  rw [hzr,hzi,Real.exp_zero,one_mul] at h
  have hnorm : ‖z‖=|x| := by simp [z,Complex.norm_real,Real.norm_eq_abs]
  have hBound : |Real.sin x-(x-x^3/6)| ≤ |x|^5*Real.exp (1/2) := by
    refine h.trans ((Complex.norm_exp_sub_sum_le_norm_mul_exp z 5).trans ?_)
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity)
  have hRead : Real.sinc x-(1-x^2/6) = (Real.sin x-(x-x^3/6))/x := by
    rw [Real.sinc_of_ne_zero hz]
    field_simp
  rw [hRead,abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hz)).mpr
  calc
    _ ≤ |x|^5*Real.exp (1/2) := hBound
    _ = Real.exp (1/2)*x^4*|x| := by
      rw [pow_succ,← abs_pow,abs_of_nonneg (by positivity : 0≤x^4)]
      ring

theorem abs_neg_log_ginibre_sinc_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1/2) :
    |-Real.log (Real.sinc x)-x^2/6| ≤ (Real.exp (1/2)+1/2)*x^4 := by
  let u := 1-Real.sinc x
  have hsmall : |x| < Real.pi/2 := by linarith only [hx,Real.pi_gt_three]
  have hLo : 0≤u := sub_nonneg.mpr (Real.sinc_le_one x)
  have hHi : u≤x^2/2 := by
    dsimp only [u]
    have h := Real.one_sub_sq_div_two_le_cos.trans (Real.cos_le_sinc hsmall)
    linarith only [h]
  have h₂ : x^2≤(1/2:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hu : |u|<1 := by rw [abs_of_nonneg hLo]; nlinarith only [hHi,h₂]
  have hRes : |-Real.log (Real.sinc x)-u|≤2*u^2 := by
    have h := Real.abs_log_sub_add_sum_range_le hu 1
    rw [abs_of_nonneg hLo] at h
    have he : 1-u=Real.sinc x := by dsimp only [u]; ring
    simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,zero_add,div_one,pow_one,
      one_add_one_eq_two] at h
    rw [show -Real.log (Real.sinc x)-u=-(u+Real.log (Real.sinc x)) by ring,abs_neg]
    rw [← he]
    refine h.trans ((div_le_iff₀ (by linarith only [hHi,h₂])).mpr ?_)
    have hProd := mul_nonneg (sq_nonneg u) (show 0≤1-2*u by nlinarith only [hHi,h₂])
    nlinarith only [hProd]
  have hSinc : |u-x^2/6|≤Real.exp (1/2)*x^4 := by
    rw [show u-x^2/6=-(Real.sinc x-(1-x^2/6)) by dsimp only [u]; ring,abs_neg]
    exact abs_ginibre_sinc_sub_quadratic_le hx
  have hSq := pow_le_pow_left₀ hLo hHi 2
  calc
    _ = |(-Real.log (Real.sinc x)-u)+(u-x^2/6)| := by ring_nf
    _ ≤ |-Real.log (Real.sinc x)-u|+|u-x^2/6| := abs_add_le _ _
    _ ≤ 2*u^2+Real.exp (1/2)*x^4 := add_le_add hRes hSinc
    _ ≤ _ := by nlinarith only [hSq]

def crossoverCompactRootQuadratic {k : ℕ} (θ : Fin k → ℝ) : ℝ :=
  ∑ p : FlagLowerEntry k, ((θ p.1-θ p.2.val)/2)^2/6

theorem abs_ginibreUnitaryWrapSinc_log_sub_quadratic {k : ℕ} (θ : Fin k → ℝ)
    (hθ : ∀ i, |θ i|≤1/2) :
    |-Real.log (ginibreUnitaryWrapSinc θ)-crossoverCompactRootQuadratic θ| ≤
      (Real.exp (1/2)+1/2) * ∑ p : FlagLowerEntry k, ((θ p.1-θ p.2.val)/2)^4 := by
  let ψ (p : FlagLowerEntry k) := (θ p.1-θ p.2.val)/2
  have hp (p : FlagLowerEntry k) : |ψ p|≤1/2 := by
    dsimp only [ψ]
    rw [abs_div,show |(2:ℝ)|=2 by norm_num]
    exact (div_le_iff₀ zero_lt_two).mpr ((abs_sub _ _).trans (by linarith [hθ p.1,hθ p.2.val]))
  have hS (p : FlagLowerEntry k) : 0<Real.sinc (ψ p) :=
    Real.sinc_pos ((hp p).trans_lt (by linarith [Real.pi_gt_three]))
  change |-Real.log (∏ p,Real.sinc (ψ p))-(∑ p, (ψ p)^2/6)|≤_
  rw [Real.log_prod (fun p _ ↦ (hS p).ne'),← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p, |-Real.log (Real.sinc (ψ p))-(ψ p)^2/6| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, (Real.exp (1/2)+1/2)*(ψ p)^4 :=
      Finset.sum_le_sum fun p _ ↦ abs_neg_log_ginibre_sinc_sub_quadratic_le (hp p)
    _ = _ := by rw [Finset.mul_sum]

theorem exists_ginibreHeatAngleReadout_log_correction (k : ℕ) :
    ∃ t₀ C : ℝ, 0<t₀ ∧ 0<C ∧ ∀ (t : ℝ) (θ : Fin k → ℝ), 0<t → t≤t₀ →
      (∀ i, |θ i|<ginibreHeatChartRadius k) →
      let R := (ginibreHeatAngleReadout t θ).re/
        (ginibreHeatGaussianPrefactor k t*ginibreHeatDiagonalGaussian t θ)
      0<R ∧ |Real.log R-(t*ginibreWeylZeroEnergy k/2+crossoverCompactRootQuadratic θ)|≤
        C*Real.exp (-1/(2*t))+(Real.exp (1/2)+1/2)*
          ∑ p : FlagLowerEntry k, ((θ p.1-θ p.2.val)/2)^4 := by
  obtain ⟨B,hB,hRel⟩ := exists_norm_ginibreHeatAngleReadout_relative k
  let T := min 1 (4*B)⁻¹
  refine ⟨T,2*B,lt_min zero_lt_one (by positivity),by positivity,?_⟩
  intro t θ ht htT hθ R
  let s := ginibreUnitaryWrapSinc θ
  let e := t*ginibreWeylZeroEnergy k/2
  let Q := ginibreHeatGaussianPrefactor k t*ginibreHeatDiagonalGaussian t θ
  let ρ := s*(ginibreHeatAngleReadout t θ).re/(Q*Real.exp e)
  have hδ : ginibreHeatChartRadius k≤1/2 := (ginibreHeatChartRadius_lt k).le.trans
    (ginibreHeatCauchyRadius_le_half k)
  have hs : 0<s := (ginibreUnitaryWrapSinc_neg_log_bounds θ (ginibreHeatChartRadius_pos k).le
    hδ fun i ↦ (hθ i).le).1
  have hQ : 0<Q := mul_pos (ginibreHeatGaussianPrefactor_pos k t ht) (Real.exp_pos _)
  have hK : (((ginibreHeatAngleReadout t θ).re:ℝ):ℂ)=ginibreHeatAngleReadout t θ :=
    ofReal_ginibreUnitaryHeatReal k t ht _
  have hr : |ρ-1|≤B*Real.exp (-1/(2*t)) := by
    have h := hRel t θ ht (htT.trans (min_le_left _ _)) hθ
    rw [← hK,← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at h
    convert h using 3
    unfold ρ Q ginibreHeatAnglePrefactor e s
    ring
  have htB : t*(4*B)≤1 := (le_div_iff₀ (show 0<4*B by positivity)).mp
    (by simpa only [one_div] using htT.trans (min_le_right (1:ℝ) (4*B)⁻¹))
  have hTiny : B*Real.exp (-1/(2*t))≤1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (ginibreHeat_exp_small_le t ht) hB.le]
  have hρ : 0<ρ := by linarith only [(abs_le.mp (hr.trans hTiny)).1]
  have hR : R=ρ*Real.exp e/s := by
    change (ginibreHeatAngleReadout t θ).re/Q = _
    dsimp only [ρ]
    field_simp [hQ.ne',(Real.exp_pos e).ne',hs.ne']
  have hLog : |Real.log ρ|≤2*B*Real.exp (-1/(2*t)) := by
    exact (ginibreHeat_abs_log_le (hr.trans hTiny)).trans
      ((mul_le_mul_of_nonneg_left hr zero_le_two).trans_eq (by ring))
  refine ⟨by rw [hR]; positivity,?_⟩
  rw [hR,Real.log_div (by positivity) hs.ne',Real.log_mul hρ.ne' (Real.exp_pos e).ne',Real.log_exp]
  rw [show Real.log ρ+e-Real.log s-(e+crossoverCompactRootQuadratic θ)=
    Real.log ρ+(-Real.log s-crossoverCompactRootQuadratic θ) by ring]
  exact (abs_add_le _ _).trans (add_le_add hLog
    (abs_ginibreUnitaryWrapSinc_log_sub_quadratic θ fun i ↦ (hθ i).le.trans hδ))

end NHBandPoisson
