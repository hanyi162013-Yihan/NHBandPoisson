module

public import NHBandPoisson.CrossoverArcCenterRegularReferenceClip

/-! The finite signed winding average of the exact regular spatial companion
converges without determinant clipping to the closed short-arc second moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

theorem exists_tendsto_crossoverArcCenterRegularReference_shortArcSecondMoment
    (l k : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) {d : ℝ} (hd : 0≤d) (hd₁ : d≤1)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    ∃ ρ₀>0, ∀ ρ∈Ioc 0 ρ₀,
      let W (n : ℕ) : ℝ := k n+1
      let hW (n : ℕ) : 0<W n := by positivity
      let T n := 3*((l n+1:ℝ)/W n)/2
      let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
      let F n m := crossoverArcCenterRegularReferenceValue ρ (k n) (W n) w d m (a n)
      Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
        ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ z,F n m z ∂μ n)) atTop
        (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ)) := by
  obtain ⟨ρ₀,M,hρ₀,hM,H⟩ := exists_eventually_integral_pow_crossoverArcCenterRegularReferenceValue_le
    l k hl hk hRatio w d a hB ha (n:=2) (by decide)
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ W hW T S μ F
  let E := Complex.exp ((d*‖w‖^2:ℝ):ℂ)
  let K (j : ℕ) := (j+1:ℝ)
  let r := (Real.sqrt (S:ℝ):ℂ)*w
  let s := (Real.sqrt (S:ℝ):ℂ)*conj w
  let μ₀ := (crossoverBrownianBridgePathLaw (S:ℝ) : Measure P)
  let A (j n : ℕ) := E*∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
    ∫ z,crossoverArcDeterminantClip (K j) (F n m z) ∂μ n)
  let G (j : ℕ) := E*∑' m : ℤ,(crossoverGaussianWindingWeight S m:ℂ)*((-1:ℂ)^m*
    ∫ f,crossoverArcDeterminantClip (K j) (crossoverArcBridgeResponse r s d m f) ∂μ₀.prod μ₀)
  have hS : 0<(S:ℝ) := by change 0<3*τ/2; positivity
  let U := (S:ℝ)+1
  let Z := ∑' m : ℤ,crossoverGaussianWindingWeight U m
  have hU : 0<U := by unfold U; positivity
  have hK j : 0<K j := by unfold K; positivity
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono
    (fun j ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))) tendsto_natCast_atTop_atTop
  have hT : Tendsto T atTop (𝓝 (S:ℝ)) := (hRatio.const_mul 3).div_const 2
  have hTn n : 0<T n := by unfold T; positivity [hW n]
  apply tendsto_crossoverArc_of_clipped_limits _ A G _
  · intro j
    exact (tendsto_crossoverArcCenterRegularReference_clip l k hl hL hk hτ hRatio hw d hρ.1 (hK j) a hB ha).const_mul E
  · exact tendsto_crossoverArcRankOneClippedCausalSecondMoment (show 0<S from hS) hd hd₁ w K hK hKtop
  · intro ε hε
    have hErr : Tendsto (fun j ↦ (‖E‖*(2*M)*Z)*(K j)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using (tendsto_inv_atTop_zero.comp hKtop).const_mul (‖E‖*(2*M)*Z)
    filter_upwards [hErr.eventually_le_const hε] with j hj
    filter_upwards [H ρ hρ.2,hT.eventually_le_const (lt_add_one (S:ℝ))] with n hn hTle
    have hFin : IsFiniteMeasure (μ n) := by unfold μ; infer_instance
    have hLp (m : ℤ) : MemLp (F n m) 2 (μ n) :=
      (memLp_two_iff_integrable_sq_norm (measurable_crossoverArcCenterRegularReferenceValue (hl n) _ _ _ _ _ _ _).aestronglyMeasurable).mpr (hn m).1
    have hClip := norm_crossoverArcWindingClip_error_le (hTn n) (hK j) (F n) hLp (fun m ↦ (hn m).2)
    have hSum : (∑' m : ℤ,crossoverGaussianWindingWeight (T n) m)≤Z :=
      (summable_crossoverGaussianWindingWeight (hTn n)).tsum_le_tsum
        (fun m ↦ crossoverGaussianWindingWeight_mono_time (hTn n) hTle m) (summable_crossoverGaussianWindingWeight hU)
    dsimp only [A]
    rw [← mul_sub,norm_mul]
    refine (mul_le_mul_of_nonneg_left (hClip.trans (mul_le_mul_of_nonneg_left hSum (by positivity))) (norm_nonneg _)).trans ?_
    convert hj using 1
    ring

end NHBandPoisson
