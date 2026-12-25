module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailDensityAsymptotics
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailTaylor
public import NHBandPoisson.PoissonSwitchBridgeEnergyScaledSmallTailSlopeTaylor

/-! The small-energy density has an expansion to every fixed order,
with coefficients obtained by differentiating the CDF expansion. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem tendsto_sq_mul_taylor_remainder {G : ℝ → ℝ} {a : ℕ → ℝ}
    (h : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ (G x-∑ j ∈ Finset.range n, a j*x^j)/x^n)
      (𝓝[>] (0:ℝ)) (𝓝 (a n))) (m : ℕ) :
    let b (j : ℕ) := if 2 ≤ j then a (j-2) else 0
    Tendsto (fun x : ℝ ↦ (x^2*G x-∑ j ∈ Finset.range m, b j*x^j)/x^m)
      (𝓝[>] (0:ℝ)) (𝓝 (b m)) := by
  intro b
  have h₀ : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (a 0)) := by simpa using h 0
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  rcases m with _ | _ | m
  · have h := (hx.pow 2).mul h₀
    simpa [b] using h
  · have h := hx.mul h₀
    rw [zero_mul] at h
    have h1 : b 1 = 0 := by norm_num [b]
    rw [h1]
    refine h.congr' ?_
    filter_upwards [hPos] with x hx
    change x*G x = (x^2*G x-∑ j ∈ Finset.range 1, b j*x^j)/x^1
    simp only [Finset.sum_range_one,show b 0 = 0 by norm_num [b],zero_mul,sub_zero,pow_one]
    field_simp [hx.ne']
  · have hB : b (m+2) = a m := by
      unfold b
      rw [ite_eq_left (by omega),show m+2-2=m by omega]
    have hP (x : ℝ) : (∑ j ∈ Finset.range (m+2), b j*x^j) = x^2*(∑ j ∈ Finset.range m, a j*x^j) := by
      rw [show m+2=2+m by omega,Finset.sum_range_add,
        show (∑ j ∈ Finset.range 2, b j*x^j) = 0 by norm_num [Finset.sum_range_succ,b],
        zero_add,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold b
      rw [ite_eq_left (by omega),show 2+j-2=j by omega,pow_add]
      ring
    change Tendsto (fun x : ℝ ↦ (x^2*G x-∑ j ∈ Finset.range (m+2), b j*x^j)/x^(m+2))
      (𝓝[>] (0:ℝ)) (𝓝 (b (m+2)))
    rw [hB]
    refine (h m).congr' ?_
    filter_upwards [hPos] with x hx
    rw [hP,pow_add]
    field_simp [hx.ne']

def reciprocalGaussianGammaDensityTaylorCoefficient (β : ℝ) (m : ℕ) : ℝ :=
  β*reciprocalGaussianGammaTaylorCoefficient β m+
    ((m-1:ℕ):ℝ)*reciprocalGaussianGammaTaylorCoefficient β (m-1)

theorem scale_mul_reciprocalGaussianGammaDensityTaylorCoefficient_div {β scale : ℝ}
    (hβ : 0 < β) (hs : 0 < scale) (n : ℕ) :
    scale*reciprocalGaussianGammaDensityTaylorCoefficient (β/scale) n =
      scale^n*reciprocalGaussianGammaDensityTaylorCoefficient β n := by
  unfold reciprocalGaussianGammaDensityTaylorCoefficient
  simp_rw [reciprocalGaussianGammaTaylorCoefficient_div hβ hs]
  cases n with
  | zero =>
    simp
    field_simp [hs.ne']
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp [hs.ne']

theorem reciprocalGaussianGammaDensityTaylorCoefficient_two {β : ℝ} (hβ : 0 < β) :
    reciprocalGaussianGammaDensityTaylorCoefficient β 2 = 9/(512*β) := by
  unfold reciprocalGaussianGammaDensityTaylorCoefficient
  norm_num
  rw [reciprocalGaussianGammaTaylorCoefficient_eq_product hβ 2,
    reciprocalGaussianGammaTaylorCoefficient_eq_product hβ 1]
  norm_num [Finset.prod_range_succ]
  field_simp [hβ.ne']
  norm_num

namespace PlanarPoissonSample

set_option maxHeartbeats 5300000 in
theorem tendsto_poissonSwitchBridgeEnergyRawDensity_smallTail_taylor_remainder (m : ℕ) :
    let β := poissonSwitchVarianceRate/8
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let f := realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0
    let b := reciprocalGaussianGammaDensityTaylorCoefficient β
    Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*f x-C*(∑ j ∈ Finset.range m, b j*x^j))/x^m)
      (𝓝[>] (0:ℝ)) (𝓝 (C*b m)) := by
  intro β C f b
  let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
  let a := reciprocalGaussianGammaTaylorCoefficient β
  let d (j : ℕ) := C*(((j:ℝ)+1)*a (j+1))
  let s (j : ℕ) := if 2 ≤ j then d (j-2) else 0
  let H (x : ℝ) := Real.exp (β/x)*(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)
  let G (x : ℝ) := K*poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope x
  have hD (n : ℕ) : Tendsto (fun x : ℝ ↦ (G x-∑ j ∈ Finset.range n, d j*x^j)/x^n)
      (𝓝[>] (0:ℝ)) (𝓝 (d n)) := by
    have he (x : ℝ) : (∑ j ∈ Finset.range n, d j*x^j) =
        C*(∑ j ∈ Finset.range n, ((j:ℝ)+1)*a (j+1)*x^j) := by
      simp only [d,Finset.mul_sum,mul_assoc]
    simpa only [he] using tendsto_poissonSwitchBridgeEnergyScaledSmallTailSlope_taylor_remainder n
  have hS : Tendsto (fun x : ℝ ↦ (x^2*G x-∑ j ∈ Finset.range m, s j*x^j)/x^m)
      (𝓝[>] (0:ℝ)) (𝓝 (s m)) :=
    tendsto_sq_mul_taylor_remainder hD m
  have hP := (tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_taylor_remainder m).const_mul β
  change Tendsto (fun x : ℝ ↦ β*((H x-C*(∑ j ∈ Finset.range m, a j*x^j))/x^m))
    (𝓝[>] 0) (𝓝 (β*(C*a m))) at hP
  have hC (j : ℕ) : β*(C*a j)+s j = C*b j := by
    by_cases hj : 2 ≤ j
    · unfold s d b reciprocalGaussianGammaDensityTaylorCoefficient
      rw [ite_eq_left hj,show j-2+1=j-1 by omega,
        show ((j-2:ℕ):ℝ)+1 = ((j-1:ℕ):ℝ) by exact_mod_cast (show j-2+1=j-1 by omega)]
      unfold a
      ring
    · have he : j-1 = 0 := by omega
      unfold s b reciprocalGaussianGammaDensityTaylorCoefficient
      rw [ite_eq_right hj,he,Nat.cast_zero,zero_mul,add_zero,add_zero]
      unfold a
      ring
  have hPoly (x : ℝ) :
      β*(C*(∑ j ∈ Finset.range m, a j*x^j))+(∑ j ∈ Finset.range m, s j*x^j) =
      C*(∑ j ∈ Finset.range m, b j*x^j) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [add_mul,mul_assoc] using congrArg (fun y : ℝ ↦ y*x^j) (hC j)
  have h := hP.add hS
  rw [hC] at h
  refine h.congr' ?_
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hPos] with x hx
  have hE : x^2*Real.exp (β/x)*f x = β*H x+x^2*G x := by
    have he := realDensityDerivativeValue_poissonSwitchBridgeEnergyRawLaw_smallTailSeries hx
    dsimp only at he
    rw [poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_sq] at he
    exact he.trans (by unfold H G; ring)
  change β*((H x-C*(∑ j ∈ Finset.range m, a j*x^j))/x^m)+
    (x^2*G x-∑ j ∈ Finset.range m, s j*x^j)/x^m = _
  rw [hE,← hPoly]
  ring

set_option maxHeartbeats 5100000 in
theorem tendsto_poissonCountNormalizedSwitchBridgeEnergyDensity_smallTail_taylor_remainder (m : ℕ) :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let b := reciprocalGaussianGammaDensityTaylorCoefficient β
    Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*poissonCountNormalizedSwitchBridgeEnergyDensity x-
      C*(∑ j ∈ Finset.range m, b j*x^j))/x^m)
      (𝓝[>] (0:ℝ)) (𝓝 (C*b m)) := by
  intro β C b
  let scale := 4/Real.pi
  let β₀ := poissonSwitchVarianceRate/8
  let a := reciprocalGaussianGammaDensityTaylorCoefficient β₀
  let f := realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0
  have hs : 0 < scale := by unfold scale; positivity
  have hβ₀ : 0 < β₀ := by unfold β₀; positivity [poissonSwitchVarianceRate_pos]
  have hβ : β₀/scale = β := by unfold β β₀ scale; rw [div_div]
  have hB (j : ℕ) : scale*b j = scale^j*a j := by
    have h := scale_mul_reciprocalGaussianGammaDensityTaylorCoefficient_div hβ₀ hs j
    rw [hβ] at h
    exact h
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hAt : Tendsto (fun x : ℝ ↦ scale*x) (𝓝[>] 0) (𝓝[>] 0) := by
    have h := (continuous_id.const_mul scale).continuousAt (x:=(0:ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [id_eq,mul_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h (hPos.mono fun _ hx ↦ mul_pos hs hx)
  have h := ((tendsto_poissonSwitchBridgeEnergyRawDensity_smallTail_taylor_remainder m).comp hAt).const_mul
    (scale^m/scale)
  change Tendsto (fun x : ℝ ↦ (scale^m/scale)*(((scale*x)^2*Real.exp (β₀/(scale*x))*f (scale*x)-
    C*(∑ j ∈ Finset.range m, a j*(scale*x)^j))/(scale*x)^m))
    (𝓝[>] 0) (𝓝 ((scale^m/scale)*(C*a m))) at h
  have hC : (scale^m/scale)*(C*a m) = C*b m := by
    calc
      _ = C*(scale^m*a m)/scale := by ring
      _ = _ := by rw [← hB]; field_simp [hs.ne']
  rw [hC] at h
  refine h.congr' ?_
  filter_upwards [hPos] with x hx
  have hP : (∑ j ∈ Finset.range m, a j*(scale*x)^j) = scale*(∑ j ∈ Finset.range m, b j*x^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow,← mul_assoc, mul_comm (a j),← hB]
    ring
  have hExp : β₀/(scale*x) = β/x := by rw [← hβ]; exact (div_div β₀ scale x).symm
  rw [hP,hExp,poissonCountNormalizedSwitchBridgeEnergyDensity_eq_rescaled_raw]
  change (scale^m/scale)*(((scale*x)^2*Real.exp (β/x)*f (scale*x)-
    C*(scale*(∑ j ∈ Finset.range m, b j*x^j)))/(scale*x)^m) =
    (x^2*Real.exp (β/x)*(scale*f (scale*x))-C*(∑ j ∈ Finset.range m, b j*x^j))/x^m
  simp only [mul_pow]
  field_simp [hs.ne',hx.ne']

end PlanarPoissonSample

end NHBandPoisson
