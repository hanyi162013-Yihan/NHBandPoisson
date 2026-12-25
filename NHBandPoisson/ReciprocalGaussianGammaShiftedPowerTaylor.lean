module

public import NHBandPoisson.ReciprocalGaussianGammaMoments
public import NHBandPoisson.InversePowerTaylor

/-! Taylor bounds for a reciprocal power integrated against any
integer moment of the reciprocal-Gaussian gamma weight. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def reciprocalGaussianGammaShiftedPowerIntegral (b p : ℝ) (shift : ℕ) (x : ℝ) : ℝ :=
  b/(Real.sqrt Real.pi*Real.Gamma (3/4))*
    (∫ t in Ioi (0:ℝ), reciprocalGaussianGammaMomentIntegrand b shift t*(1+x*t)^(-p))

def reciprocalGaussianGammaShiftedPowerCoefficient (β p : ℝ) (shift n : ℕ) : ℝ :=
  inversePowerTaylorCoefficient p n*Real.Gamma (3/4+((shift+n:ℕ):ℝ))/
    (Real.Gamma (3/4)*β^(shift+n))

set_option maxHeartbeats 4250000 in
theorem abs_reciprocalGaussianGammaShiftedPowerIntegral_taylor_remainder_le {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    {p : ℝ} (hp : 0 ≤ p) (shift n : ℕ) :
    |reciprocalGaussianGammaShiftedPowerIntegral b p shift x-reciprocalGaussianGammaFactor b 0*
      (∑ j ∈ Finset.range n, reciprocalGaussianGammaShiftedPowerCoefficient (b^2) p shift j*x^j)| ≤
      reciprocalGaussianGammaFactor b 0*|reciprocalGaussianGammaShiftedPowerCoefficient (b^2) p shift n| * x^n := by
  let c := b/(Real.sqrt Real.pi*Real.Gamma (3/4))
  let F (t : ℝ) := reciprocalGaussianGammaMomentIntegrand b shift t*(1+x*t)^(-p)
  let T (j : ℕ) (t : ℝ) := (inversePowerTaylorCoefficient p j*x^j)*reciprocalGaussianGammaMomentIntegrand b (shift+j) t
  let M (t : ℝ) := (|inversePowerTaylorCoefficient p n| * x^n)*reciprocalGaussianGammaMomentIntegrand b (shift+n) t
  let G (t : ℝ) := F t-∑ j ∈ Finset.range n, T j t
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : ContinuousOn F (Ioi 0) := by
    have hU : ContinuousOn (fun t : ℝ ↦ (1+x*t)^(-p)) (Ioi 0) :=
      ((continuous_id.const_mul x).const_add 1).continuousOn.rpow_const fun t ht ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx (show 0 < t from ht).le)).ne'
    exact (continuousOn_reciprocalGaussianGammaMomentIntegrand b shift).mul hU
  have hF : IntegrableOn F (Ioi 0) := by
    refine (integrableOn_reciprocalGaussianGammaMomentIntegrand hb shift).mono'
      (hC.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have ht₀ : 0 ≤ t := (show 0 < t from ht).le
    have h1 : 1 ≤ 1+x*t := le_add_of_nonneg_right (mul_nonneg hx ht₀)
    have hN : 0 ≤ reciprocalGaussianGammaMomentIntegrand b shift t := by
      unfold reciprocalGaussianGammaMomentIntegrand
      positivity
    change ‖reciprocalGaussianGammaMomentIntegrand b shift t*(1+x*t)^(-p)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hN (Real.rpow_nonneg (zero_le_one.trans h1) _))]
    exact mul_le_of_le_one_right hN (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hp))
  have hT (j : ℕ) : IntegrableOn (T j) (Ioi 0) :=
    (integrableOn_reciprocalGaussianGammaMomentIntegrand hb (shift+j)).const_mul _
  have hM : IntegrableOn M (Ioi 0) := (integrableOn_reciprocalGaussianGammaMomentIntegrand hb (shift+n)).const_mul _
  have hG : IntegrableOn G (Ioi 0) := hF.sub (integrable_finsetSum _ (fun j _ ↦ hT j))
  have hBound (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : |G t| ≤ M t := by
    have ht' : 0 ≤ t := (show 0 < t from ht).le
    let w := reciprocalGaussianGammaMomentIntegrand b shift t
    have hw : 0 ≤ w := by unfold w reciprocalGaussianGammaMomentIntegrand; positivity
    have he : G t = w*((1+x*t)^(-p)-
        ∑ j ∈ Finset.range n, inversePowerTaylorCoefficient p j*(x*t)^j) := by
      unfold G
      rw [mul_sub,Finset.mul_sum]
      change F t-(∑ j ∈ Finset.range n, T j t) = F t- _
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      unfold T w reciprocalGaussianGammaMomentIntegrand
      rw [mul_pow,pow_add]
      ring
    rw [he,abs_mul,abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left
      (abs_inversePower_taylor_remainder_le p hp n (mul_nonneg hx ht')) hw).trans_eq ?_
    unfold M w reciprocalGaussianGammaMomentIntegrand
    rw [mul_pow,pow_add]
    ring
  have hI := (abs_integral_le_integral_abs (μ:=volume.restrict (Ioi (0:ℝ))) (f:=G)).trans
    (setIntegral_mono_on hG.abs hM measurableSet_Ioi hBound)
  have hTInt (j : ℕ) : c*(∫ t in Ioi (0:ℝ), T j t) =
      reciprocalGaussianGammaFactor b 0*(reciprocalGaussianGammaShiftedPowerCoefficient (b^2) p shift j*x^j) := by
    unfold T
    rw [integral_const_mul,show ∀ a d : ℝ, c*(a*d) = a*(c*d) by intro a d; ring,
      normalized_reciprocalGaussianGammaMoment hb]
    unfold reciprocalGaussianGammaShiftedPowerCoefficient
    ring
  have hGInt : c*(∫ t in Ioi (0:ℝ), G t) = reciprocalGaussianGammaShiftedPowerIntegral b p shift x-
      reciprocalGaussianGammaFactor b 0*(∑ j ∈ Finset.range n,
        reciprocalGaussianGammaShiftedPowerCoefficient (b^2) p shift j*x^j) := by
    unfold G
    rw [integral_sub hF (integrable_finsetSum _ (fun j _ ↦ hT j)),
      integral_finsetSum _ (fun j _ ↦ hT j),mul_sub,Finset.mul_sum,Finset.mul_sum]
    simp_rw [hTInt]
    rfl
  have hMInt : c*(∫ t in Ioi (0:ℝ), M t) =
      reciprocalGaussianGammaFactor b 0*|reciprocalGaussianGammaShiftedPowerCoefficient (b^2) p shift n| * x^n := by
    unfold M
    rw [integral_const_mul,show ∀ a d : ℝ, c*(a*d) = a*(c*d) by intro a d; ring,
      normalized_reciprocalGaussianGammaMoment hb]
    unfold reciprocalGaussianGammaShiftedPowerCoefficient
    rw [abs_div,abs_mul,abs_of_pos (show 0 < Real.Gamma (3/4+((shift+n:ℕ):ℝ)) by positivity),
      abs_of_pos (show 0 < Real.Gamma (3/4)*(b^2)^(shift+n) by positivity)]
    ring
  rw [← hGInt,← hMInt,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hI hc


theorem tendsto_reciprocalGaussianGammaShiftedPowerIntegral_taylor_remainder {b : ℝ} (hb : 0 < b)
    {p : ℝ} (hp : 0 ≤ p) (shift n : ℕ) :
    Tendsto (fun x : ℝ ↦ (reciprocalGaussianGammaShiftedPowerIntegral b p shift x-reciprocalGaussianGammaFactor b 0*
      (∑ j ∈ Finset.range n, reciprocalGaussianGammaShiftedPowerCoefficient (b^2) p shift j*x^j))/x^n)
      (𝓝[>] (0:ℝ)) (𝓝 (reciprocalGaussianGammaFactor b 0*reciprocalGaussianGammaShiftedPowerCoefficient (b^2) p shift n)) := by
  let A := reciprocalGaussianGammaFactor b 0
  let a := reciprocalGaussianGammaShiftedPowerCoefficient (b^2) p shift
  let P (m : ℕ) (x : ℝ) := ∑ j ∈ Finset.range m, a j*x^j
  let f := reciprocalGaussianGammaShiftedPowerIntegral b p shift
  have hSmall : Tendsto (fun x : ℝ ↦ A*|a (n+1)| * x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (continuous_id.const_mul (A*|a (n+1)|)).continuousAt (x:=(0:ℝ)).tendsto
    simpa only [id_eq,mul_zero] using h.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hSmall
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hPos] with x hx
  change dist ((f x-A*P n x)/x^n) (A*a n) ≤ A*|a (n+1)| * x
  have hEq : ((f x-A*P n x)/x^n)-A*a n = (f x-A*P (n+1) x)/x^n := by
    unfold P
    rw [Finset.sum_range_succ]
    field_simp [hx.ne']
    ring
  have hBound := abs_reciprocalGaussianGammaShiftedPowerIntegral_taylor_remainder_le hb hx.le hp shift (n+1)
  change |f x-A*P (n+1) x| ≤ A*|a (n+1)| * x^(n+1) at hBound
  rw [Real.dist_eq,hEq,abs_div,abs_of_pos (pow_pos hx n),div_le_iff₀ (pow_pos hx n)]
  simpa only [pow_succ',mul_assoc] using hBound

end NHBandPoisson
