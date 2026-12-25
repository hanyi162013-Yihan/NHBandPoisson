module

public import NHBandPoisson.GinibreNormalizedGramClipping
public import NHBandPoisson.GinibreConditionalChartRemoval

/-! The positive Gram exclusion is contained in a fixed frame-action
tail in the original Haar Schur integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ

set_option maxHeartbeats 3800000 in
theorem ginibreFrameMassAction_le_of_outside_gramIncrementChart {k l : ℕ}
    (B : J[l]→M[k]) (hB : ∀ i,(B i).PosDef) {r : ℝ} (hr : 0≤r)
    (hOut : B∉ginibreGramIncrementChart k l r) :
    (schurScalarCoercivityConstant/2)*min (r^2) r≤
      frameMassAction B (frameMassThreePointAverage (finRotate (l+1)) B) := by
  classical
  choose S hS hSsq using fun i ↦ exists_posDef_squareRoot (hB i)
  let U (i : J[l]) := (hS i).isUnit.unit
  have hU (i : J[l]) : frameMassGram (U i)=B i := by
    unfold frameMassGram U
    rw [IsUnit.unit_spec,show (S i)ᴴ=S i from (hS i).isHermitian.eq,hSsq]
  have hU' : frameMassGram ∘ U=B := funext hU
  obtain ⟨i,hi⟩ : ∃ i,¬ginibreFrameGramPairInside r (B i) (B (finRotate (l+1) i)) := by
    by_contra! h
    exact hOut h
  rw [← hU']
  exact frameMassAction_lower_bound_of_gramPairOutside (finRotate (l+1)) U hr i
    (by simpa only [hU] using hi)

def ginibreSchurHaarOutsideGramChart {k l n m : ℕ}
    (d : (F[k]⊕Fin m)≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F[k]→ℂ) (r : ℝ) : ℝ≥0∞ := by
  classical
  let W := k+1+n
  let Y := complexUnitaryHaar (F[k]⊕Fin m)
  let B (u : ComplexUnitary (F[k]⊕Fin m)) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  exact ENNReal.ofReal (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1))*
    ∫⁻ u : ComplexUnitary (F[k]⊕Fin m),
      if B u∉ginibreGramIncrementChart k l r then
        ∫⁻ v : FlagLowerEntry (k+1)→ℂ,
          schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
            ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)*
          schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹) u z v
      else 0 ∂Y

set_option maxHeartbeats 6500000 in
theorem ginibreSchurHaarOutsideGramChart_le_chartError {k l n m : ℕ}
    (d : (F[k]⊕Fin m)≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (z : F[k]→ℂ) {r : ℝ} (hr : 0≤r) (q : ℝ) (D : Set M[k]) :
    let t := (schurScalarCoercivityConstant/2)*min (r^2) r
    ginibreSchurHaarOutsideGramChart d p z r≤ginibreSchurHaarChartError d p z q 0 t D := by
  intro t
  classical
  have hW : 0<k+1+n := by omega
  let W : ℝ≥0 := ((k+1+n:ℕ):ℝ≥0)
  let S := schurFlagReindexedRingSupport d
  let σ := (6*W)⁻¹
  have hBad :
      (ginibreRadialAngularRejected (l:=l) q 0 D)ᶜ=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h : x.2∈ginibreAngularFieldFailure 0 := ⟨0,ginibreAngularStepEnergy_nonneg _⟩
    exact hx (Or.inr h)
  unfold ginibreSchurHaarOutsideGramChart ginibreSchurHaarChartError ginibreSchurHaarMarkedChartError
  simp only [one_mul,hBad,Measure.restrict_empty,integral_zero_measure,sub_zero]
  refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
  filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right (k+1) n),
    ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ p)] with u hMass hPivot
  let B := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  by_cases hOut : B∉ginibreGramIncrementChart k l r
  · have hAction : t≤schurFlagRingFrameAction d (schurFlagUnitaryColumns u) := by
      unfold schurFlagRingFrameAction
      simp_rw [schurFlagRingBlockCovariance_eq_threePointAverage hL]
      exact ginibreFrameMassAction_le_of_outside_gramIncrementChart B hMass hr hOut
    rw [ite_eq_left hOut,ite_eq_left hAction]
    apply lintegral_mono
    intro v
    apply mul_le_mul' le_rfl
    have hDet : schurFlagHaarDetMoment S p σ u z v≠⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (schurFlagComplementGaussianMoment_ne_top S p σ)
        ENNReal.ofReal_ne_top) (schurFlagHaarDetMoment_le_poly_cost d p hW σ u z v hPivot)
    have he : ENNReal.ofReal ‖((schurFlagHaarDetMoment S p σ u z v).toReal:ℂ)‖ =
        schurFlagHaarDetMoment S p σ u z v := by
      rw [Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hDet]
    exact he.ge
  · rw [ite_eq_right hOut]
    exact bot_le

theorem exists_ginibreSchurHaarOutsideGramChart_le_inverse_width (k : ℕ)
    {δ R r : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hR : 0≤R) (hr : 0<r) :
    ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ},3≤l+1 →
      W₀≤((k+1+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((k+1+n:ℕ):ℝ)≤η →
      ∀ (d : (F[k]⊕Fin m)≃Site (k+1+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
        (a : ℂ) (z : F[k]→ℂ) {e : ℝ},‖a‖≤1 → 0≤e → e^2≤1-δ →
      (∀ i,‖z i‖≤e) →
      let W := ((k+1+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let ρ := R/Real.sqrt (W*L)
      e≤‖a‖+ρ → (∀ i,‖z i-a‖≤ρ) →
      ginibreSchurHaarOutsideGramChart d p z r≤ENNReal.ofReal W⁻¹ := by
  let t := (schurScalarCoercivityConstant/2)*min (r^2) r
  have ht : 0<t := mul_pos (half_pos schurScalarCoercivityConstant_pos)
    (lt_min (sq_pos_of_pos hr) hr)
  obtain ⟨η,W₀,hη,hW₀,H⟩ := exists_ginibreSchurHaarTubeError_le_inverse_width
    (Nat.succ_pos k) hδ hδ' hR hr (θ:=0) le_rfl ht.le (Or.inr ht)
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL hWidth hRatio d p a z e ha he hBulk hz W L ρ he' hz'
  exact (ginibreSchurHaarOutsideGramChart_le_chartError d p hL z hr.le (e^2) _).trans
    (H hL hWidth hRatio d p a z ha he hBulk hz he' hz')

end NHBandPoisson
