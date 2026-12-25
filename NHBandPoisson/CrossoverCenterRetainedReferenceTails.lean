module

public import NHBandPoisson.CrossoverPositiveLikelihoodTail
public import NHBandPoisson.CrossoverCenterWishartTiltedTube
public import NHBandPoisson.CrossoverCenterAngularCompactLikelihood
public import NHBandPoisson.CrossoverSpatialCriticalRegularHeightTail
public import NHBandPoisson.CrossoverConeFreePathHeatTransition
public import NHBandPoisson.GinibreRedistributedPolarIntegral

/-! Bounds on the complements of the positive frame and Wishart
restrictions, under the same reference measures as the marked tests. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

theorem crossoverCenterAngularCompactLikelihood_mono
    {k l : ℕ} {b c : ℝ} (hbc : b≤c) (t : ℝ)
    (ζ : ComplexUnitary (Fin k)→Matrix (Fin k) (Fin k) ℂ)
    (Z : (J[l]→ComplexUnitary (Fin k))→(J[l]×(Fin k×Fin k)→ℝ)) :
    crossoverCenterAngularCompactLikelihood b t ζ Z ≤ crossoverCenterAngularCompactLikelihood c t ζ Z := by
  intro u
  unfold crossoverCenterAngularCompactLikelihood
  have hs : {v : J[l]→ComplexUnitary (Fin k) | ∀ i,ginibreAngularStepEnergy (v i)<b} ⊆
      {v : J[l]→ComplexUnitary (Fin k) | ∀ i,ginibreAngularStepEnergy (v i)<c} :=
    fun v hv i ↦ (hv i).trans_le hbc
  exact indicator_le_indicator_of_subset hs (fun _ ↦ Real.exp_nonneg _) u

set_option maxHeartbeats 3300000 in
theorem tendsto_crossoverCenterFrame_clippingBox_exception (k : ℕ)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hW : ∀ n,0<W n) (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ β : ℝ} (hτ : 0<τ) (hβ : 0<β)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
      (ginibreFrameClippingBox β)ᶜ) atTop (𝓝 0) := by
  let T n := ginibreFrameTrueTangentMeasure k (l n) (W n) 0
  let V n := (ginibreFrameClippingBox β : Set X[k,l n])ᶜ
  obtain ⟨m,hm,hM⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k (fun _ ↦ 0)
    (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hl hW hWidth hτ hRatio
  have hR : ∀ᶠ n in atTop,((l n+1:ℕ):ℝ)/(W n:ℝ) ≤ τ+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRatio.eventually_le_const (by linarith : τ<τ+1)
  have hOff : Tendsto (fun n ↦ T n (V n)) atTop (𝓝 0) := by
    refine (tendsto_lintegral_crossoverPositiveExactLikelihood_offBox k (fun _ ↦ 0) (δ:=1)
      zero_lt_one le_rfl (by positivity : 0<τ+1) hβ (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
      l W hl hWidth hR).congr fun n ↦ ?_
    unfold T
    rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,
      withDensity_apply _ ((measurableSet_ginibreFrameClippingBox β).compl)]
  let c := (ENNReal.ofReal (m/2))⁻¹
  have hc : c≠⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (half_pos hm)).ne'
  have hTail : Tendsto (fun n ↦ c*T n (V n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hOff (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTail
    (.of_forall fun _ ↦ bot_le) ?_
  have hmTop : ENNReal.ofReal (m/2)<ENNReal.ofReal m :=
    (ENNReal.ofReal_lt_ofReal_iff hm).mpr (half_lt_self hm)
  filter_upwards [hM.eventually_const_lt hmTop] with n hn
  unfold ginibreFrameNormalizedTrueTangentMeasure
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hn.le) le_rfl

def crossoverCenterRetainedWishartDomain (k l : ℕ) (r : ℝ) : Set S[k,l] :=
  {R | ∀ i,(R i).PosDef ∧ ‖R i-1‖≤r}

theorem measurableSet_crossoverCenterRetainedWishartDomain (k l : ℕ) (r : ℝ) :
    MeasurableSet (crossoverCenterRetainedWishartDomain k l r) := by
  rw [show crossoverCenterRetainedWishartDomain k l r =
      (⋂ i, (fun R : S[k,l] ↦ R i) ⁻¹' {A : M[k] | A.PosDef}) ∩ ginibreScalarWishartTube r by
    ext R
    simp only [crossoverCenterRetainedWishartDomain,ginibreScalarWishartTube,mem_inter_iff,mem_iInter,
      mem_preimage,mem_ofPred_eq,forall_and]]
  exact (MeasurableSet.iInter fun i ↦ (measurableSet_crossoverPositiveCone (k+1)).preimage
    (measurable_pi_apply i)).inter (measurableSet_ginibreScalarWishartTube r)

theorem ae_crossoverSpatialWishartField_posDef (k l W : ℕ) (hW : 0<W) (hk : k+1≤W) :
    ∀ᵐ R ∂Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1)),∀ i,(R i).PosDef := by
  let ρ := ginibreScaledWishartLaw (W:ℝ) W (k+1)
  let : IsProbabilityMeasure ρ := isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  have hP : ∀ᵐ R ∂ρ,R.PosDef :=
    ae_ginibreScaledWishartLaw_posDef_of_le (W:ℝ≥0) (by exact_mod_cast hW) hk
  exact (ae_all_iff.mpr fun i : J[l] ↦
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : J[l] ↦ ρ) (i:=i)) hP)

theorem ae_crossoverCenterWishartRadialTilt_posDef (k l W : ℕ) (hW : 0<W) (hk : k+1≤W) :
    ∀ᵐ R ∂crossoverCenterWishartRadialTilt k l W,∀ i,(R i).PosDef := by
  have h := ae_crossoverSpatialWishartField_posDef k l W hW hk
  unfold crossoverCenterWishartRadialTilt
  dsimp only
  split_ifs
  · exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le h) _
  · exact h

set_option maxHeartbeats 4300000 in
theorem tendsto_crossoverCenterWishartRadialTilt_retained_exception (k : ℕ)
    (l W : ℕ→ℕ) (hW : ∀ n,0<W n) (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ r : ℝ} (hr : 0<r)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ crossoverCenterWishartRadialTilt k (l n) (W n)
      (crossoverCenterRetainedWishartDomain k (l n) r)ᶜ) atTop (𝓝 0) := by
  obtain ⟨_,s,hs₀,hs,hT⟩ := exists_tendsto_crossoverCenterWishartRadialTilt_tube k l W hW hWidth hRatio
  have hNat : Tendsto W atTop atTop := tendsto_atTop.2 fun m ↦ by
    filter_upwards [hWidth.eventually_ge_atTop (m:ℝ)] with n hn
    exact_mod_cast hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hNat.eventually_ge_atTop (k+1),hs.eventually_le_const hr] with n hn hsn
  let μ := crossoverCenterWishartRadialTilt k (l n) (W n)
  have hP := ae_crossoverCenterWishartRadialTilt_posDef k (l n) (W n) (hW n) hn
  apply measure_mono_ae
  filter_upwards [hP] with R hR hRbad
  by_contra hRgood
  exact hRbad fun i ↦ ⟨hR i,(not_not.mp hRgood i).trans hsn⟩

end NHBandPoisson
