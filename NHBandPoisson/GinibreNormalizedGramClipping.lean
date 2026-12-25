module

public import NHBandPoisson.GinibreFrameTrueClippingMass
public import NHBandPoisson.GinibrePhysicalGramSimplexAlignment
public import NHBandPoisson.GinibreSimplexSchurRecentering

/-! The positive-frame increment chart depends only on the normalized
Gram field, so the cutoff is available in the original Schur integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

def ginibreGramIncrementChart (k l : ℕ) (r : ℝ) :
    Set (Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :=
  {B | ∀ i,ginibreFrameGramPairInside r (B i) (B (finRotate (l+1) i))}

theorem measurableSet_ginibreGramIncrementChart (r : ℝ) :
    MeasurableSet (ginibreGramIncrementChart k l r) := by
  rw [show ginibreGramIncrementChart k l r =
    ⋂ i : J,{B : J→M | ginibreFrameGramPairInside r (B i) (B (finRotate (l+1) i))} by
      ext B; simp [ginibreGramIncrementChart]]
  apply MeasurableSet.iInter
  intro i
  have hF : Continuous (fun B : J→M ↦ B i) := continuous_apply i
  have hG : Continuous (fun B : J→M ↦ B (finRotate (l+1) i)) := continuous_apply _
  exact ((Matrix.posSemidef_is_closed.preimage (hG.sub (hF.const_smul (Complex.ofReal (Real.exp (-r)))))).inter
    (Matrix.posSemidef_is_closed.preimage ((hF.const_smul (Complex.ofReal (Real.exp r))).sub hG))).measurableSet

theorem ginibreFrameGramPairInside_congruence_iff {r : ℝ} (A B T : M)
    (hT : IsUnit T) :
    ginibreFrameGramPairInside r (T*A*Tᴴ) (T*B*Tᴴ) ↔ ginibreFrameGramPairInside r A B := by
  refine ⟨fun h ↦ ?_,fun h ↦ ginibreFrameGramPairInside_congruence h T⟩
  have hInv := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  have hCancel (C : M) : T⁻¹*(T*C*Tᴴ)*(T⁻¹)ᴴ=C := by
    calc
      _ = (T⁻¹*T)*C*(T⁻¹*T)ᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hInv,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have h' := ginibreFrameGramPairInside_congruence h T⁻¹
  rwa [hCancel A,hCancel B] at h'

set_option maxHeartbeats 3300000 in
theorem ginibreNormalizeSchurMassField_mem_incrementChart_iff
    (A : J→M) (hA : ∀ i,(A i).PosDef) (r : ℝ) :
    ginibreNormalizeSchurMassField A∈ginibreGramIncrementChart k l r ↔
      A∈ginibreGramIncrementChart k l r := by
  have hTotal : (∑ i,A i).PosDef := Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hA i)
  obtain ⟨S,hS,hSS⟩ := exists_posDef_squareRoot hTotal
  have hRoot : CFC.sqrt (∑ i,A i)=S := by
    rw [← hSS,CFC.sqrt_mul_self S hS.posSemidef.nonneg]
  have hF (i : J) : ginibreNormalizeSchurMassField A i=S⁻¹*A i*(S⁻¹)ᴴ := by
    unfold ginibreNormalizeSchurMassField
    rw [hRoot,show (S⁻¹)ᴴ=S⁻¹ from hS.inv.isHermitian.eq]
  change (∀ i,ginibreFrameGramPairInside r (ginibreNormalizeSchurMassField A i)
    (ginibreNormalizeSchurMassField A (finRotate (l+1) i))) ↔
    ∀ i,ginibreFrameGramPairInside r (A i) (A (finRotate (l+1) i))
  simp_rw [hF,ginibreFrameGramPairInside_congruence_iff _ _ _ hS.inv.isUnit]

theorem ginibreFrameNormalizedGram_mem_incrementChart_iff (x : X) (r : ℝ) :
    ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))∈
      ginibreGramIncrementChart k l r ↔
    ginibreFrameClosedAnchoredReadout x∉ginibreAnchoredFrameOutsideGramChart r := by
  let A := anchoredConeField (ginibreFrameClosedAnchoredReadout x)
  have hA (i : J) : (A i).PosDef := by
    rw [show A i=_ from ginibreFrameClosedAnchoredReadout_gram x i]
    apply Matrix.PosDef.mul_conjTranspose_self
    exact Matrix.vecMul_injective_of_isUnit (ginibreFrameActualTangentPrefix x i).isUnit
  rw [ginibreNormalizeSchurMassField_mem_incrementChart_iff A hA]
  simp only [ginibreGramIncrementChart,ginibreAnchoredFrameOutsideGramChart,Set.mem_iUnion,
    Set.mem_ofPred_eq,not_exists,not_not,A]

theorem exists_ginibreFrameNormalizedGram_incrementChart_subset_clippingBox {ε : ℝ}
    (hε : 0<ε) (k : ℕ) :
    ∃ r>0,∀ l : ℕ,∀ x : GinibreHermitianComponent (k+1)→RingIncrements (l+1),
      ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))∈
        ginibreGramIncrementChart k l r → x∈ginibreFrameClippingBox ε := by
  obtain ⟨r,hr,H⟩ := exists_ginibreFrameClippingBox_compl_subset_outsideGramChart hε k
  refine ⟨r,hr,fun l x hx ↦ ?_⟩
  by_contra hn
  exact (ginibreFrameNormalizedGram_mem_incrementChart_iff x r).mp hx (H l x hn)


set_option maxHeartbeats 4200000 in
theorem ginibreFrameTrueLikelihood_offNormalizedGramChart_le
    (W w : ℕ) (hW : 0<W) (hw : k+1<w) (hkw : 2*(k+1)≤w)
    {a q c r δ : ℝ} (ha : 0<a) (haW : a*(W:ℝ)≤w) (hq : 0≤q)
    (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hc : 0≤c) (hr : 0≤r)
    (hWidth : ((6*w:ℕ):ℝ)+c≤(1-q)*W) :
    let Z := ginibreFrameTangentFreePartition (k+1) l q W
    let B (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let t := (schurScalarCoercivityConstant/2)*min (r^2) r
    Z*(ginibreFrameTrueTangentMeasure k l W q) (B ⁻¹' (ginibreGramIncrementChart k l r)ᶜ) ≤
      ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W*
        Real.exp (-c*t+(l:ℝ)*ginibreFrameTailRate (k+1) a)) := by
  intro Z B t
  let A := ginibreAnchoredFrameOutsideGramChart (k:=k) (n:=l) r
  let T := ginibreFrameClosedAnchoredReadout (k:=k) (n:=l)
  have hA : MeasurableSet A := measurableSet_ginibreAnchoredFrameOutsideGramChart r
  have hPre : B ⁻¹' (ginibreGramIncrementChart k l r)ᶜ=T ⁻¹' A := by
    ext x
    change B x∉ginibreGramIncrementChart k l r ↔ T x∈A
    simpa only [not_not] using not_congr (ginibreFrameNormalizedGram_mem_incrementChart_iff x r)
  rw [hPre,ginibreFrameTrueTangentMeasure,withDensity_apply _
    (measurable_ginibreFrameClosedAnchoredReadout hA)]
  calc
    _ = ∫⁻ y in A,ginibrePositiveFrameConeWeight W q (anchoredConeField y)
          ∂Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure (k+1)) :=
      (lintegral_ginibrePositiveFrameCone_on_eq_tangent W hq hδ hδ' hBulk hW hA).symm
    _ ≤ _ := lintegral_ginibrePositiveFrameConeWeight_outsideGramChart W w hW hw hkw
      ha haW hq hc hr hWidth

theorem ginibreSchurMassShiftedTriangularIntegral_retained_eq_indicator (W n : ℕ) (q θ : ℝ)
    (z : Fin (k+1)→ℂ) (D : Set M) (C : Set (J→M)) (mark : (J→M)→ℝ) :
    ginibreSchurMassShiftedTriangularIntegral W q z (ginibreSchurGramRetainedTest z q θ D n C mark)=
      C.indicator (fun B ↦ mark B • ginibreSchurMassShiftedTriangularIntegral W q z
        (fun p ↦ ginibreSchurGramRetainedMoment z q θ D n p.1 p.2) B) := by
  classical
  funext B
  by_cases hB : B∈C
  · rw [indicator_of_mem hB]
    unfold ginibreSchurMassShiftedTriangularIntegral
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun v ↦ by
      simp only [ginibreSchurGramRetainedTest,hB,ite_true]
      exact smul_comm _ _ _
  · rw [indicator_of_notMem hB]
    unfold ginibreSchurMassShiftedTriangularIntegral
    simp only [ginibreSchurGramRetainedTest,hB,ite_false,smul_zero,integral_zero]

end NHBandPoisson
