module

public import NHBandPoisson.CrossoverCenterAngularHaarRestriction
public import NHBandPoisson.CrossoverSpatialCriticalAllDefectLimit
public import NHBandPoisson.CrossoverSpatialStrictPinMassOn
public import NHBandPoisson.CrossoverSpatialShrinkingCutoffComparison

/-! The exterior of the hard Haar image is controlled by a smaller
physical angular defect cutoff. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × (J[l]→G[k])
local notation "V[" k "," l "]" => Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ

def crossoverCenterRetainedRadialAngularDomain (k l : ℕ) (r R b : ℝ) : Set C[k,l] :=
  {y | ∀ i, ‖crossoverSpatialRadialRead k l y i-1‖≤r} ×ˢ
    (ginibreCyclicHeightIncrements ⁻¹' crossoverCenterPhysicalAngularChart k l R b)

theorem exists_crossoverSpatialRegularRadialAngularDomain_subset_centerChart
    (k : ℕ) {R b : ℝ} (hR : 0<R) (hb : 0<b) :
    ∃ q>0, ∀ (l : ℕ) {r r' q' : ℝ}, r'≤r → q'≤q →
      crossoverSpatialRegularRadialAngularDomain k l r' q' ⊆
        crossoverCenterRetainedRadialAngularDomain k l r R b := by
  obtain ⟨q,hq,H⟩ := exists_crossoverCenterPhysicalAngularChart_contains_small_steps k hR hb
  exact ⟨q,hq,fun l _ _ _ hr hq' _ h ↦
    ⟨fun i ↦ (h.1 i).trans hr,H l (fun i ↦ (h.2 i).trans_le hq')⟩⟩

set_option maxHeartbeats 9400000 in
theorem tendsto_crossoverCenterRetainedChart_exceptionMass_zero
    (k : ℕ) {D₀ A₀ γ β r R b : ℝ} (hD₀ : 0≤D₀) (hγ : 0<γ)
    (hβ : 0<β) (hr : 0<r) (hR : 0<R) (hb : 0<b)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n,0<W n) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (z : ∀ n,F[k]→ℂ) (D : ℕ→M[k]) (a : ∀ n,J[l n]→ℂ) (ε : ℕ→ℝ)
    (hSource : ∀ᶠ n in atTop, Matrix.diagonal (z n)=(ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2=1 ∧ (∀ i,‖a n i‖≤A₀) ∧
      (∀ i,ginibreHilbertSchmidtSq (D n-a n i • (1:M[k]))≤D₀))
    (U : ∀ n,X[k,l n]→V[k,l n])
    (hU : ∀ᶠ n in atTop,∀ x,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x)=1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ=1) :
    let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let B n := (ginibreFrameClippingBox β : Set X[k,l n])
    let C n := crossoverCenterRetainedRadialAngularDomain k (l n) r R b
    Tendsto (fun n ↦
      (∫⁻ x in (B n)ᶜ,crossoverSpatialPhysicalFullStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) ∂μ n) +
      (∫⁻ x in B n,crossoverSpatialPhysicalStrictPinMassOn k (l n) (W n)
        x (U n x) (z n) (a n) (ε n) (C n)ᶜ ∂μ n)) atTop (𝓝 0) := by
  intro μ B C
  obtain ⟨q,hq,H⟩ := exists_crossoverSpatialRegularRadialAngularDomain_subset_centerChart k hR hb
  obtain ⟨r₀,r',q',_,_,_,hr',hq',hB,HDef⟩ :=
    exists_tendsto_crossoverSpatialAllDefectMass_below_cutoffs k (A₀:=A₀) hD₀ hγ hβ hr hq
      l W hl hW hWpos hRatio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (HDef z D a ε hSource U hU) (.of_forall fun _ ↦ bot_le) ?_
  refine .of_forall fun n ↦ ?_
  let S := crossoverSpatialPositiveDefectDomain (k:=k) (l:=l n) r₀
  let A := crossoverSpatialRegularRadialAngularDomain k (l n) r' q'
  let f (x : X[k,l n]) := crossoverSpatialPhysicalFullStrictMass k (l n) (W n)
    x (U n x) (z n) (a n) (ε n)
  let g (x : X[k,l n]) := crossoverSpatialPhysicalStrictPinMassOn k (l n) (W n)
    x (U n x) (z n) (a n) (ε n) (C n)ᶜ
  let d (x : X[k,l n]) := crossoverSpatialPhysicalDefectStrictMass k (l n) (W n)
    x (U n x) (z n) (a n) (ε n) r' q' 0
  have hSub : (B n)ᶜ⊆S := by
    intro x hx
    by_contra hs
    exact hx (hB x (not_not.mp hs))
  have hg (x : X[k,l n]) : g x≤f x := by
    unfold f
    rw [← crossoverSpatialPhysicalStrictPinMassOn_univ k (l n) (W n) x (U n x) (z n) (a n) (ε n)]
    unfold g crossoverSpatialPhysicalStrictPinMassOn
    exact mul_le_mul' le_rfl (lintegral_mono fun _ ↦ lintegral_mono_set (subset_univ _))
  have hd (x : X[k,l n]) : g x≤d x := by
    unfold d
    rw [← crossoverSpatialPhysicalStrictPinMassOn_defect]
    unfold g crossoverSpatialPhysicalStrictPinMassOn
    exact mul_le_mul' le_rfl (lintegral_mono fun _ ↦ lintegral_mono_set
      (compl_subset_compl.mpr (H (l n) hr' hq')))
  have hS := measurableSet_crossoverSpatialPositiveDefectDomain (k:=k) (l:=l n) r₀
  have hBset := measurableSet_ginibreFrameClippingBox (k:=k) (n:=l n) β
  have hOff :
      (∫⁻ x in (B n)ᶜ,f x ∂μ n) + (∫⁻ x in S∩B n,f x ∂μ n) = ∫⁻ x in S,f x ∂μ n := by
    have h := lintegral_add_compl f hBset (μ:=(μ n).restrict S)
    rwa [Measure.restrict_restrict hBset,Measure.restrict_restrict hBset.compl,
      inter_eq_left.mpr hSub,inter_comm (B n) S,add_comm] at h
  change (∫⁻ x in (B n)ᶜ,f x ∂μ n) + (∫⁻ x in B n,g x ∂μ n) ≤
    (∫⁻ x in S,f x ∂μ n) + ∫⁻ x in Sᶜ,d x ∂μ n
  rw [← lintegral_add_compl g hS (μ:=(μ n).restrict (B n)),Measure.restrict_restrict hS,
    Measure.restrict_restrict hS.compl,← add_assoc]
  exact add_le_add ((add_le_add le_rfl (lintegral_mono hg)).trans_eq hOff)
    ((lintegral_mono hd).trans (lintegral_mono_set inter_subset_left))

end NHBandPoisson
