module

public import NHBandPoisson.CrossoverSpatialCriticalAllDefectLimit
public import NHBandPoisson.CrossoverSpatialCriticalRegularPinComparison
public import NHBandPoisson.CrossoverSpatialCriticalRegularHeightTail
public import NHBandPoisson.CrossoverSpatialCutoffSchedule

/-! Fixed-cutoff exceptional mass estimates admit a slowly shrinking
choice of the cutoffs, compatible with the regular source comparison. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

def crossoverSpatialPositiveDefectDomain {k l : ℕ} (r : ℝ) : Set X[k,l] :=
  {x | crossoverPositiveDefectSet r (crossoverSpatialPositiveFreeCoordinates x) ≠ ∅}

theorem measurableSet_crossoverSpatialPositiveDefectDomain {k l : ℕ} (r : ℝ) :
    MeasurableSet (crossoverSpatialPositiveDefectDomain (k:=k) (l:=l) r) := by
  have hFree : Measurable (crossoverSpatialPositiveFreeCoordinates (k:=k) (l:=l)) :=
    (measurable_ginibreFrameSuccessiveClosure l (k+1)).fst.comp
      measurable_ginibreFrameTangentFreeCoordinates
  have h := measurableSet_crossoverPositiveDefectSector (k:=k) (n:=l) r ∅
  have hEq : (crossoverSpatialPositiveDefectDomain (k:=k) (l:=l) r)ᶜ =
      crossoverSpatialPositiveFreeCoordinates ⁻¹'
        {y | crossoverPositiveDefectSet r y = ∅} := by
    ext x
    simp only [crossoverSpatialPositiveDefectDomain, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_preimage, not_not]
  exact MeasurableSet.of_compl (hEq ▸ h.preimage hFree)

def crossoverSpatialExceptionMass (k l W : ℕ) (V : X[k,l] → N[k,l])
    (z : F[k] → ℂ) (a : J[l] → ℂ) (ε r₀ r q : ℝ) : ℝ≥0∞ :=
  let S := crossoverSpatialPositiveDefectDomain (k:=k) (l:=l) r₀
  let μ := ginibreFrameNormalizedTrueTangentMeasure k l W 0
  (∫⁻ x in S, crossoverSpatialPhysicalFullStrictMass k l W x (V x) z a ε ∂μ) +
    (∫⁻ x in Sᶜ, crossoverSpatialPhysicalDefectStrictMass k l W x (V x) z a ε r q 0 ∂μ)

def crossoverSpatialRetainedHeightDomain {k l : ℕ} (r H : ℝ) : Set X[k,l] :=
  (crossoverSpatialPositiveDefectDomain r)ᶜ ∩
    {x | ∀ i, max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H}

theorem measurableSet_crossoverSpatialRetainedHeightDomain {k l : ℕ} (r H : ℝ) :
    MeasurableSet (crossoverSpatialRetainedHeightDomain (k:=k) (l:=l) r H) := by
  refine (measurableSet_crossoverSpatialPositiveDefectDomain r).compl.inter ?_
  have h := (measurableSet_crossoverSpatialAnchoredHeightBad k l H).compl
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_lt]

set_option maxHeartbeats 12000000 in
theorem exists_crossoverSpatialShrinkingCutoffComparison_pair (k : ℕ)
    {γ H K B D₀ : ℝ} (hγ : 0 < γ) (hH : 0 < H) (hK : 0 ≤ K) (hB : 0 ≤ B) (hD₀ : 0 ≤ D₀)
    {βMax : ℝ} (hβMax : 0 < βMax)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (z : (n : ℕ) → F[k] → ℂ) (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ)
    (hSource : ∀ᶠ n in atTop,
      Matrix.diagonal (z n) = (ε n:ℂ) • Matrix.diagonal (ξ n) ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      ‖Matrix.diagonal (ξ n)‖ ≤ B ∧ (∀ i, ‖a n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (Matrix.diagonal (ξ n)-a n i • (1:M[k])) ≤ D₀))
    (b : (n : ℕ) → J[l n] → ℂ)
    (hSecond : ∀ᶠ n in atTop, (∀ i, ‖b n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (Matrix.diagonal (ξ n)-b n i • (1:M[k])) ≤ D₀))
    (V : (n : ℕ) → X[k,l n] → N[k,l n])
    (hV : ∀ᶠ n in atTop, ∀ x,
      let U := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (V n x)ᴴ*(V n x) = 1 ∧ (V n x)*(V n x)ᴴ+U*Uᴴ = 1) :
    ∃ r₀ r q : ℕ → ℝ, (∀ n, 0 < r₀ n ∧ 0 < r n ∧ 0 < q n) ∧
      Tendsto r atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
    (∀ n, (crossoverSpatialPositiveDefectDomain (k:=k) (l:=l n) (r₀ n))ᶜ ⊆ ginibreFrameClippingBox βMax) ∧
    Tendsto (fun n ↦ crossoverSpatialExceptionMass k (l n) (W n) (V n) (z n) (a n) (ε n) (r₀ n) (r n) (q n))
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ crossoverSpatialExceptionMass k (l n) (W n) (V n) (z n) (b n) (ε n) (r₀ n) (r n) (q n))
      atTop (𝓝 0) ∧
    ∃ c : ℕ → ℝ≥0∞, Tendsto c atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (T : X[k,l n] → M[k]),
        let E := crossoverSpatialRetainedHeightDomain (k:=k) (l:=l n) (r₀ n) H
        (∀ x ∈ E, ‖T x‖ ≤ B ∧ (T x).trace = (Matrix.diagonal (ξ n)).trace) →
        (∫⁻ x in E, crossoverSpatialPhysicalPinDifferenceMass k (l n) (W n)
          x (V n x) (ξ n) (T x) (a n) (r n) (q n) ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ c n := by
  obtain ⟨β,hβ,HCompare⟩ := exists_eventually_crossoverSpatialCriticalRegularPinDifferenceMass_le
    k hγ hH hK hB l W hl hW hWpos hRatio
  let f := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hf : 0 < f := by unfold f; rw [card_ginibreHermitianComponent]; positivity
  let s (j : ℕ) := ((j:ℝ)+1)⁻¹
  have hs j : 0 < s j := inv_pos.mpr (by positivity)
  have hsl : Tendsto s atTop (𝓝 0) := by
    have ht : Tendsto (fun j : ℕ ↦ (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp ht
  let cap j := min (min β βMax) (s j/f)
  have hCap j : 0 < cap j := lt_min (lt_min hβ hβMax) (div_pos (hs j) hf)
  let D (n : ℕ) := Matrix.diagonal (ξ n)
  let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let F (source : (n : ℕ) → J[l n] → ℂ) (r₀ r q : ℝ) (n : ℕ) :=
    crossoverSpatialExceptionMass k (l n) (W n) (V n) (z n) (source n) (ε n) r₀ r q
  have hChoice (j : ℕ) : ∃ r₀ r q : ℝ, 0 < r₀ ∧ 0 < r ∧ 0 < q ∧ r ≤ s j ∧ q ≤ (s j)^2 ∧
      (∀ {L : ℕ} (x : X[k,L]), crossoverPositiveDefectSet r₀
        (crossoverSpatialPositiveFreeCoordinates x) = ∅ → x ∈ ginibreFrameClippingBox (cap j)) ∧
      Tendsto (F a r₀ r q) atTop (𝓝 0) ∧ Tendsto (F b r₀ r q) atTop (𝓝 0) := by
    obtain ⟨r₀,r,q,hr₀,hr,hq,hrCap,hqCap,hClip,hDef⟩ :=
      exists_tendsto_crossoverSpatialAllDefectMass_below_cutoffs
        k (A₀:=K) hD₀ hγ (hCap j) (hs j) (sq_pos_of_pos (hs j)) l W hl hW hWpos hRatio
    refine ⟨r₀,r,q,hr₀,hr,hq,hrCap,hqCap,hClip,hDef z D a ε ?_ V hV,hDef z D b ε ?_ V hV⟩
    · exact hSource.mono fun _ h ↦ ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩
    · filter_upwards [hSource,hSecond] with n h hb
      exact ⟨h.1,h.2.1,hb.1,hb.2⟩
  choose r₀ r q hr₀ hr hq hrCap hqCap hClip haDef hbDef using hChoice
  obtain ⟨j,hj,hF⟩ := exists_crossoverSpatialCutoffSchedule
    (fun j n ↦ F a (r₀ j) (r j) (q j) n ≤ ENNReal.ofReal (s j) ∧
      F b (r₀ j) (r j) (q j) n ≤ ENNReal.ofReal (s j))
    (fun j ↦ ((haDef j).eventually_le_const (ENNReal.ofReal_pos.mpr (hs j))).and
      ((hbDef j).eventually_le_const (ENNReal.ofReal_pos.mpr (hs j))))
  have hslj := hsl.comp hj
  have hrLim : Tendsto (r ∘ j) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n ↦ (hr _).le) (.of_forall fun n ↦ hrCap _) hslj
  have hqLim : Tendsto (q ∘ j) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n ↦ (hq _).le) (.of_forall fun n ↦ hqCap _)
      (by simpa only [Function.comp_def, zero_pow (by decide : (2:ℕ) ≠ 0)] using hslj.pow 2)
  have hUpper : Tendsto (fun n ↦ ENNReal.ofReal (s (j n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hslj
  have hFrame (n : ℕ) (x : X[k,l n])
      (hx : x ∈ (crossoverSpatialPositiveDefectDomain (r₀ (j n)))ᶜ) : x ∈ ginibreFrameClippingBox (cap (j n)) :=
    hClip (j n) x (not_not.mp hx)
  refine ⟨r₀ ∘ j,r ∘ j,q ∘ j,(fun n ↦ ⟨hr₀ _,hr _,hq _⟩),hrLim,hqLim,?_,?_,?_,?_⟩
  · exact fun n x hx i h ↦ ((hFrame n x hx) i h).trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (.of_forall fun _ ↦ bot_le) (hF.mono fun _ h ↦ h.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (.of_forall fun _ ↦ bot_le) (hF.mono fun _ h ↦ h.2)
  · let E (n : ℕ) := crossoverSpatialRetainedHeightDomain (k:=k) (l:=l n) (r₀ (j n)) H
    refine HCompare (s ∘ j) (r ∘ j) (q ∘ j) hslj (.of_forall fun n ↦ ⟨(hs _).le,hrCap _,hqCap _⟩)
      E (fun _ ↦ measurableSet_crossoverSpatialRetainedHeightDomain _ _)
      (.of_forall fun n x hx i h ↦ ((hFrame n x hx.1) i h).trans ((min_le_left _ _).trans (min_le_left _ _)))
      ?_ ξ a V ?_
    · exact .of_forall fun n x hx ↦ ⟨(fun i ↦ max_le_iff.mp (hx.2 i)),fun i ↦ by
        refine (ginibreFrameCoordinateSize_le_clipping (hCap _).le x (hFrame n x hx.1) i).trans ?_
        change f*cap (j n) ≤ s (j n)
        rw [mul_comm]
        exact (le_div_iff₀ hf).mp (min_le_right _ _)⟩
    · filter_upwards [hSource,hV] with n hs hVn
      exact ⟨hs.2.2.2.1,hs.2.2.1,fun x _ ↦ hVn x⟩

set_option maxHeartbeats 10000000 in
theorem exists_crossoverSpatialShrinkingCutoffComparison (k : ℕ)
    {γ H K B D₀ : ℝ} (hγ : 0 < γ) (hH : 0 < H) (hK : 0 ≤ K) (hB : 0 ≤ B) (hD₀ : 0 ≤ D₀)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (z : (n : ℕ) → F[k] → ℂ) (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ)
    (hSource : ∀ᶠ n in atTop,
      Matrix.diagonal (z n) = (ε n:ℂ) • Matrix.diagonal (ξ n) ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      ‖Matrix.diagonal (ξ n)‖ ≤ B ∧ (∀ i, ‖a n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (Matrix.diagonal (ξ n)-a n i • (1:M[k])) ≤ D₀))
    (V : (n : ℕ) → X[k,l n] → N[k,l n])
    (hV : ∀ᶠ n in atTop, ∀ x,
      let U := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (V n x)ᴴ*(V n x) = 1 ∧ (V n x)*(V n x)ᴴ+U*Uᴴ = 1) :
    ∃ r₀ r q : ℕ → ℝ, (∀ n, 0 < r₀ n ∧ 0 < r n ∧ 0 < q n) ∧
      Tendsto r atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
    let S (n : ℕ) := {x : X[k,l n] | crossoverPositiveDefectSet (r₀ n)
      (crossoverSpatialPositiveFreeCoordinates x) ≠ ∅}
    let E (n : ℕ) := (S n)ᶜ ∩ {x : X[k,l n] | ∀ i, max ‖ginibreFrameAnchoredPrefix x i‖
      ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H}
    let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    Tendsto (fun n ↦
      (∫⁻ x in S n, crossoverSpatialPhysicalFullStrictMass k (l n) (W n)
        x (V n x) (z n) (a n) (ε n) ∂μ n) +
      (∫⁻ x in (S n)ᶜ, crossoverSpatialPhysicalDefectStrictMass k (l n) (W n)
        x (V n x) (z n) (a n) (ε n) (r n) (q n) 0 ∂μ n)) atTop (𝓝 0) ∧
    ∀ (T : (n : ℕ) → X[k,l n] → M[k]),
      (∀ᶠ n in atTop, ∀ x ∈ E n, ‖T n x‖ ≤ B ∧ (T n x).trace = (Matrix.diagonal (ξ n)).trace) →
      Tendsto (fun n ↦ ∫⁻ x in E n, crossoverSpatialPhysicalPinDifferenceMass k (l n) (W n)
        x (V n x) (ξ n) (T n x) (a n) (r n) (q n) ∂μ n) atTop (𝓝 0) := by
  obtain ⟨r₀,r,q,hR,hr,hq,_,hMass,_,c,hc,hBound⟩ :=
    exists_crossoverSpatialShrinkingCutoffComparison_pair k hγ hH hK hB hD₀ zero_lt_one
      l W hl hW hWpos hRatio z ξ a ε hSource a
      (hSource.mono fun _ hs ↦ ⟨hs.2.2.2.1,hs.2.2.2.2⟩) V hV
  refine ⟨r₀,r,q,hR,hr,hq,hMass,?_⟩
  intro T hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hBound,hT] with n hBnd h
  exact hBnd (T n) h

end NHBandPoisson
