module

public import NHBandPoisson.CriticalRingEigenlineLogEdgeLaw
public import NHBandPoisson.GaussianPairFromSum
public import NHBandPoisson.ObservationTotalVariationLimit

/-! Two microscopic log increments at a fixed separation have a
bivariate Gaussian limit whose correlation is given by the Green function. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

def nearOriginRingMicroscopicGaussianPair (d : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  gaussianPairFromSum nearOriginRingMicroscopicVariance.toNNReal (quadraticRingZeroGreenRoot^d)

set_option maxHeartbeats 13000000 in
theorem tendsto_rightEigenlineScaledLogEdgePair_near_origin_of_referenceLimit
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) {b : ℝ} (hB₀ : |b| ≤ 1)
    (hRef : Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n)
      (by have := hk n; omega)).val (j n))
      atTop (𝓝 (nearOriginRingMicroscopicVariance*b))) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ (ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) 0 y,
        ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) (j n) y)))
      atTop (𝓝 (gaussianPairFromSum nearOriginRingMicroscopicVariance.toNNReal b)) := by
  obtain ⟨v,hV,_,_,hRep,hTV⟩ := exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin_at
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy (fun _ ↦ 0)
  let σ := nearOriginRingMicroscopicVariance
  let γ := centeredGaussianProbability σ.toNNReal
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  let c (n : ℕ) := Real.sqrt (W n)
  have hc (n : ℕ) : 0 < c n := Real.sqrt_pos.mpr (by dsimp [W]; positivity)
  let J (n : ℕ) := RingCoordinateKernel (0:Fin (L n))
  let T (n : ℕ) := ringCoordinateSplit 0 (v n) (hV n).ne' (c n) (hc n).ne'
  let I (n : ℕ) := rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)
  let P (n : ℕ) := (I n).map (T n)
  let N (n : ℕ) := (P n).map Prod.snd
  let Q (n : ℕ) := γ.prod (N n)
  let a (n : ℕ) := (v n).val (j n)/(v n).val 0
  let Y (n : ℕ) (y : J n) := c n*y.val.val (j n)
  let R (n : ℕ) := (N n).map (Y n)
  let B (n : ℕ) (p : ℝ × ℝ) := (p.1,a n*p.1+p.2)
  let C (n : ℕ) := Prod.map (id : ℝ → ℝ) (Y n)
  let X (n : ℕ) := ringScaledLogIncrementCoordinate (W n) (j n)
  let E (n : ℕ) (y : RingIncrements (L n)) := (ringScaledLogIncrementCoordinate (W n) 0 y,X n y)
  let G (n : ℕ) := B n ∘ C n
  have hT (n : ℕ) : Measurable (T n) := (T n).continuous.measurable
  have hY (n : ℕ) : Measurable (Y n) := (measurable_ringScaledLogIncrementCoordinate _ _).comp measurable_subtype_coe
  have hB (n : ℕ) : Continuous (B n) := continuous_fst.prodMk ((continuous_fst.const_mul _).add continuous_snd)
  have hC (n : ℕ) : Measurable (C n) := measurable_id.prodMap (hY n)
  have hG (n : ℕ) : Measurable (G n) := (hB n).measurable.comp (hC n)
  have hEq (n : ℕ) (p : ℝ × J n) : E n ((T n).symm p) = G n p := by
    have hF := ringCoordinateSplit_fst (0:Fin (L n)) (v n) (hV n).ne' (c n) (hc n).ne' ((T n).symm p)
    change (T n ((T n).symm p)).1 = ringScaledLogIncrementCoordinate (W n) 0 ((T n).symm p) at hF
    rw [ContinuousLinearEquiv.apply_symm_apply] at hF
    apply Prod.ext hF.symm
    change c n*((T n).symm p).val (j n) = a n*p.1+c n*p.2.val.val (j n)
    rw [show (T n).symm p = p.2.val+(p.1/(c n*(v n).val 0)) • v n from
      ringCoordinateSplit_symm_apply _ _ _ _ _ _]
    change c n*(p.2.val.val (j n)+(p.1/(c n*(v n).val 0))*(v n).val (j n)) = _
    unfold a
    field_simp [(hc n).ne',(hV n).ne']
    exact add_comm _ _
  have hPe (n : ℕ) : (P n).map (G n) = (I n).map (E n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((I n : Measure (RingIncrements (L n))).map (T n)).map (G n)) =
      (I n : Measure (RingIncrements (L n))).map (E n)
    rw [Measure.map_map (hG n) (hT n)]
    congr 1
    funext y
    have h := (hEq n (T n y)).symm
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  have hMarg (n : ℕ) : (P n).map (Prod.snd ∘ G n) = (I n).map (X n) := by
    have h := congrArg ProbabilityMeasure.toMeasure (hPe n)
    change (P n : Measure (ℝ × J n)).map (G n) =
      (I n : Measure (RingIncrements (L n))).map (E n) at h
    have hE : Measurable (E n) := (measurable_ringScaledLogIncrementCoordinate _ _).prodMk
      (measurable_ringScaledLogIncrementCoordinate _ _)
    apply ProbabilityMeasure.toMeasure_injective
    change (P n : Measure (ℝ × J n)).map (Prod.snd ∘ G n) =
      (I n : Measure (RingIncrements (L n))).map (Prod.snd ∘ E n)
    rw [← Measure.map_map measurable_snd (hG n),h,Measure.map_map measurable_snd hE]
  have hQe (n : ℕ) : (Q n).map (C n) = γ.prod (R n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((γ : Measure ℝ).prod (N n : Measure (J n))).map (C n) =
      (γ : Measure ℝ).prod ((N n : Measure (J n)).map (Y n))
    simpa only [Measure.map_id] using (Measure.map_prod_map (γ : Measure ℝ) (N n : Measure (J n))
      measurable_id (hY n)).symm
  have hQMap (n : ℕ) {Z : Type} [MeasurableSpace Z] {F : ℝ × ℝ → Z} (hF : Measurable F) :
      (Q n).map (F ∘ C n) = (γ.prod (R n)).map F := by
    have h := congrArg ProbabilityMeasure.toMeasure (hQe n)
    apply ProbabilityMeasure.toMeasure_injective
    change (Q n : Measure (ℝ × J n)).map (F ∘ C n) =
      (γ.prod (R n) : Measure (ℝ × ℝ)).map F
    rw [← Measure.map_map hF (hC n)]
    exact congrArg (Measure.map F) h
  have hq (n : ℕ) : 0 ≤ ‖z n‖^2 := sq_nonneg _
  have hqLim : Tendsto (fun n ↦ ‖z n‖^2) atTop (𝓝 0) := by
    refine squeeze_zero hq (fun n ↦ ?_) hEnergy
    exact le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_pos (k n))
  have hkb (n : ℕ) : 1 ≤ k n := by have := hk n; omega
  have hqb (n : ℕ) : ‖z n‖^2 ≤ 1/2 := by linarith only [hBulk n]
  have hV₀ : Tendsto (fun n ↦ (v n).val 0) atTop (𝓝 σ) := by
    have h := tendsto_flatScoreDirection_at_offset_of_near_origin
      (fun n ↦ ‖z n‖^2) hq hqb hqLim k hkb hK v hRep (fun _ ↦ 0) 0 (Eventually.of_forall fun _ ↦ rfl)
    simpa only [pow_zero,mul_one,σ,nearOriginRingMicroscopicVariance] using h
  have hVj : Tendsto (fun n ↦ (v n).val (j n)) atTop (𝓝 (σ*b)) :=
    tendsto_flatScoreDirection_of_referenceLimit
      (fun n ↦ ‖z n‖^2) hq hqb hqLim k hkb v hRep j hRef
  have hA : Tendsto a atTop (𝓝 b) := by
    have h := hVj.div hV₀ nearOriginRingMicroscopicVariance_pos.ne'
    rwa [mul_div_cancel_left₀ _ nearOriginRingMicroscopicVariance_pos.ne'] at h
  have hTV' : Tendsto (fun n ↦ tvDist (P n : Measure (ℝ × J n)) (Q n : Measure (ℝ × J n))) atTop (𝓝 0) := hTV
  have hDiagTV := tendsto_tvDist_rightEigenlineScaledLogEdge_near_origin_at
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy j
  have hDiag : Tendsto (fun n ↦ (I n).map (X n)) atTop (𝓝 γ) := by
    have hId (K : ProbabilityMeasure ℝ) : K.map id = K := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id
    have hLim : Tendsto (fun _ : ℕ ↦ γ.map id) atTop (𝓝 γ) := by
      rw [hId]
      exact tendsto_const_nhds
    exact (tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero
      (fun n ↦ (I n).map (X n)) (fun _ ↦ γ) (fun _ ↦ id) (fun _ ↦ measurable_id)
      hDiagTV hLim).congr fun n ↦ hId ((I n).map (X n))
  have hMargLim := hDiag.congr fun n ↦ (hMarg n).symm
  have hTVsymm : Tendsto (fun n ↦ tvDist (Q n : Measure (ℝ × J n)) (P n : Measure (ℝ × J n))) atTop (𝓝 0) :=
    hTV'.congr fun n ↦ tvDist_comm _ _
  have hS := tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero Q P
    (fun n ↦ Prod.snd ∘ G n) (fun n ↦ measurable_snd.comp (hG n)) hTVsymm hMargLim
  have hSum : Tendsto (fun n ↦ (γ.prod (R n)).map (fun p : ℝ × ℝ ↦ a n*p.1+p.2)) atTop (𝓝 γ) := by
    refine hS.congr fun n ↦ ?_
    exact hQMap n (F := fun p : ℝ × ℝ ↦ a n*p.1+p.2)
      ((continuous_fst.const_mul (a n)).add continuous_snd).measurable
  have hGaus := tendsto_gaussianPair_of_gaussianSum σ.toNNReal hA hB₀ R hSum
  have hInd : Tendsto (fun n ↦ (Q n).map (G n)) atTop (𝓝 (gaussianPairFromSum nearOriginRingMicroscopicVariance.toNNReal b)) :=
    hGaus.congr fun n ↦ (hQMap n (F := B n) (hB n).measurable).symm
  exact (tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P Q G hG hTV' hInd).congr hPe


set_option maxHeartbeats 13000000 in
theorem tendsto_rightEigenlineScaledLogEdgePair_near_origin
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) (d : ℕ) (hj : ∀ᶠ n in atTop, (j n).val = d) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ (ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) 0 y,
        ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) (j n) y)))
      atTop (𝓝 (nearOriginRingMicroscopicGaussianPair d)) := by
  have hb : |quadraticRingZeroGreenRoot^d| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) abs_quadraticRingZeroGreenRoot_lt_one.le
  exact tendsto_rightEigenlineScaledLogEdgePair_near_origin_of_referenceLimit
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy j hb
    (tendsto_quadraticRingZeroCoordinateDirection_at_offset _ hK j d hj)

end NHBandPoisson
