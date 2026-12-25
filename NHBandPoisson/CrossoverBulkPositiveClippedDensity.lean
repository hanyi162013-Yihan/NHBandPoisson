module

public import NHBandPoisson.CrossoverFrozenFrameCoordinates
public import NHBandPoisson.CrossoverPositiveFrameContiguity
public import NHBandPoisson.CrossoverCoupledFramePairMoments
public import NHBandPoisson.GinibreFrameQuadraticRemainderTransfer
public import NHBandPoisson.GinibreFrameTransferDensityMoments

/-! The positive likelihood and its hierarchical change of measure
have a joint second moment on the retained positive chart. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

def crossoverBulkPositiveClippedLikelihood (ε q W : ℝ) (u : U[k,l]) : ℝ≥0∞ :=
  (ginibreFrameClippingBox ε).indicator
    (fun x ↦ ENNReal.ofReal (Real.exp (-W*ginibreFrameExactClosedRemainder q x))) u

def crossoverBulkPositiveClippedReferenceDensity (ε q W : ℝ) (x : Fin l→X) : ℝ≥0∞ :=
  ginibreFrameHierarchicalDensity l q W (k+1) x*
    crossoverBulkPositiveClippedLikelihood ε q W ((ginibreFrameQuadraticReadoutEquiv (k+1) l).symm x)

private theorem measurable_crossoverBulkPositiveClippedLikelihood (ε q W : ℝ) :
    Measurable (crossoverBulkPositiveClippedLikelihood (k:=k) (l:=l) ε q W) :=
  (((measurable_ginibreFrameExactClosedRemainder q).const_mul (-W)).exp.ennreal_ofReal).indicator
    (measurableSet_ginibreFrameClippingBox ε)

theorem measurable_crossoverBulkPositiveClippedReferenceDensity (ε q W : ℝ) :
    Measurable (crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l) ε q W) :=
  (measurable_ginibreFrameHierarchicalDensity q W (k+1)).mul
    ((measurable_crossoverBulkPositiveClippedLikelihood ε q W).comp (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm.measurable)

private theorem lintegral_mul_sq_le_of_density {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d g : Ω→ℝ≥0∞} (hd : Measurable d) (hg : Measurable g) :
    (∫⁻ x,(d x*g x)^2 ∂μ)≤(∫⁻ x,(d x)^3 ∂μ)+(∫⁻ x,(g x)^4 ∂μ.withDensity d) := by
  rw [lintegral_withDensity_eq_lintegral_mul μ hd (hg.pow_const 4),
    ← lintegral_add_left (hd.pow_const 3)]
  apply lintegral_mono
  intro x
  change (d x*g x)^2≤(d x)^3+d x*(g x)^4
  rcases le_total (d x) ((g x)^2) with h|h
  · calc
      _ = d x*(d x*(g x)^2) := by ring
      _ ≤ d x*((g x)^2*(g x)^2) :=
        mul_le_mul' le_rfl (mul_le_mul' h le_rfl)
      _ = d x*(g x)^4 := by ring
      _ ≤ _ := le_add_self
  · calc
      _ = (d x)^2*(g x)^2 := mul_pow _ _ _
      _ ≤ (d x)^2*d x := mul_le_mul' le_rfl h
      _ = (d x)^3 := by ring
      _ ≤ _ := le_self_add

set_option maxHeartbeats 3400000 in
theorem exists_lintegral_sq_crossoverBulkPositiveClippedReferenceDensity_le
    {δ H : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (k : ℕ) :
    ∃ ε₀ : ℝ,∃ B : ℝ≥0∞,0<ε₀ ∧ B≠⊤ ∧
      ∀ {l : ℕ},3≤l+1 → ∀ {q W ε : ℝ},0≤q → q≤1-δ → 0<W →
        0<ε → ε≤ε₀ → (l+1:ℝ)/W≤H →
      ∀ hK : (ginibreCyclicComplexRowCovariance l q W).PosDef,
      (∫⁻ x : Fin l→HermitianMatrixCoordinates (k+1),
        (crossoverBulkPositiveClippedReferenceDensity ε q W x)^2
        ∂ginibreFrameHierarchicalLaw l q W hK (k+1))≤B := by
  obtain ⟨B,hB,hD⟩ := exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le
    (H:=H) hδ hδ₁ (k+1) 3
  obtain ⟨ε₀,C,hε₀,_,hG⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le
    (H:=H) hδ hδ₁ k 4
  refine ⟨ε₀,B+ENNReal.ofReal C,hε₀,ENNReal.add_ne_top.mpr ⟨hB,ENNReal.ofReal_ne_top⟩,?_⟩
  intro l hl q W ε hq hBulk hW hε hCut hRatio hK
  let μ := ginibreFrameHierarchicalLaw l q W hK (k+1)
  let d := ginibreFrameHierarchicalDensity l q W (k+1)
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
  let w := crossoverBulkPositiveClippedLikelihood (k:=k) (l:=l) ε q W
  let g := w ∘ e.symm
  have hd : Measurable d := measurable_ginibreFrameHierarchicalDensity q W (k+1)
  have hg : Measurable g := (measurable_crossoverBulkPositiveClippedLikelihood ε q W).comp e.symm.measurable
  have h₁ : (∫⁻ x,(d x)^3 ∂μ)≤B := hD hq hBulk hW hRatio
  have hMP : MeasurePreserving e (ginibreFrameQuadraticTangentMeasure k l q W) (μ.withDensity d) :=
    measurePreserving_ginibreFrameQuadraticReadoutEquiv hq hδ hδ₁ hBulk hW
  have h₂ : (∫⁻ x,(g x)^4 ∂μ.withDensity d)≤ENNReal.ofReal C := by
    rw [← hMP.lintegral_comp (hg.pow_const 4)]
    have hEq : (fun x ↦ (g (e x))^4) =
        (ginibreFrameClippingBox ε).indicator
          (fun x : U[k,l] ↦ ENNReal.ofReal (Real.exp (-4*W*ginibreFrameExactClosedRemainder q x))) := by
      funext x
      have hw : g (e x)=w x := congrArg w (e.symm_apply_apply x)
      rw [hw]
      by_cases hx : x∈ginibreFrameClippingBox ε
      · unfold w crossoverBulkPositiveClippedLikelihood
        rw [indicator_of_mem hx,indicator_of_mem hx,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      · unfold w crossoverBulkPositiveClippedLikelihood
        rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_pow (by decide : (4:ℕ)≠0)]
    rw [hEq,lintegral_indicator (measurableSet_ginibreFrameClippingBox ε)]
    exact hG hl hq hBulk hW hε hCut hRatio
  exact (lintegral_mul_sq_le_of_density μ hd hg).trans (add_le_add h₁ h₂)


theorem map_crossoverBulkPositiveClippedReferenceDensity
    {δ q : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hBulk : q≤1-δ)
    (W : ℕ) (hW : 0<W) (ε : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance l q (W:ℝ)).PosDef) :
    let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
    ((ginibreFrameTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)).map e =
      (ginibreFrameHierarchicalLaw l q (W:ℝ) hK (k+1)).withDensity
        (crossoverBulkPositiveClippedReferenceDensity ε q (W:ℝ)) := by
  intro e
  let μ := ginibreFrameHierarchicalLaw l q (W:ℝ) hK (k+1)
  let ν := ginibreFrameQuadraticTangentMeasure k l q (W:ℝ)
  let d := ginibreFrameHierarchicalDensity l q (W:ℝ) (k+1)
  let w := crossoverBulkPositiveClippedLikelihood (k:=k) (l:=l) ε q (W:ℝ)
  let g := w ∘ e.symm
  have hg : Measurable g := (measurable_crossoverBulkPositiveClippedLikelihood ε q (W:ℝ)).comp e.symm.measurable
  have hMP : MeasurePreserving e ν (μ.withDensity d) :=
    measurePreserving_ginibreFrameQuadraticReadoutEquiv hq hδ hδ₁ hBulk (by exact_mod_cast hW)
  have hw : w=g ∘ e := by
    funext x
    exact (congrArg w (e.symm_apply_apply x)).symm
  rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,
    restrict_withDensity (measurableSet_ginibreFrameClippingBox ε),
    ← withDensity_indicator (measurableSet_ginibreFrameClippingBox ε)]
  change (ν.withDensity w).map e=_
  rw [hw,map_withDensity_comp_of_measurePreserving hMP hg,
    ← withDensity_mul μ (measurable_ginibreFrameHierarchicalDensity _ _ _) hg]
  rfl

theorem integrable_and_integral_sq_crossoverBulkPositiveClippedReferenceDensity_toReal
    {q W ε : ℝ} (hK : (ginibreCyclicComplexRowCovariance l q W).PosDef)
    {B : ℝ≥0∞} (hB : B≠⊤)
    (hMom : (∫⁻ x : Fin l→X,(crossoverBulkPositiveClippedReferenceDensity ε q W x)^2
      ∂ginibreFrameHierarchicalLaw l q W hK (k+1))≤B) :
    let μ := ginibreFrameHierarchicalLaw l q W hK (k+1)
    let w (x : Fin l→X) := (crossoverBulkPositiveClippedReferenceDensity ε q W x).toReal
    Integrable (fun x ↦ (w x)^2) μ ∧ (∫ x,(w x)^2 ∂μ)≤B.toReal := by
  intro μ w
  have hw : Measurable w := (measurable_crossoverBulkPositiveClippedReferenceDensity ε q W).ennreal_toReal
  apply integrable_nonneg_le_toReal_of_lintegral_ofReal_le (hw.pow_const 2) (fun _ ↦ sq_nonneg _) hB
  refine (lintegral_mono fun x ↦ ?_).trans hMom
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2

end NHBandPoisson
