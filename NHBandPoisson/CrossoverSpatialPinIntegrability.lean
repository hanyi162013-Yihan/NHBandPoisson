module

public import NHBandPoisson.CrossoverSpatialBoundedPinTests

/-! At positive finite aspect ratio, the individual pin integrals are
absolutely convergent on the full normalized coordinate domain. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])
local notation "Ω[" k "," l "]" => X[k,l] × ((P[k] → ℂ) × C[k,l])

def crossoverSpatialPinCoordinateWeight (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (p : Ω[k,l]) : ℂ :=
  crossoverSpatialMicroscopicPinCoordinateWeight k l W p.1 (crossoverSpatialPhysicalComplement p.1) ξ a
    p.2.1 p.2.2

theorem measurable_crossoverSpatialPinCoordinateWeight (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ) :
    Measurable (crossoverSpatialPinCoordinateWeight k l W ξ a) := by
  let read (p : Ω[k,l]) : (X[k,l] × (P[k] → ℂ)) × C[k,l] := ((p.1,p.2.1),p.2.2)
  have hRead : Measurable read := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  let f (p : (X[k,l] × (P[k] → ℂ)) × C[k,l]) :=
    crossoverSpatialMicroscopicPinCoordinateWeight k l W p.1.1 (crossoverSpatialPhysicalComplement p.1.1)
      ξ a p.1.2 p.2
  have hf : Measurable f := measurable_crossoverSpatialMicroscopicPinCoordinateWeight k l W
    crossoverSpatialPhysicalComplement measurable_crossoverSpatialPhysicalComplement ξ a
  change Measurable (f ∘ read)
  exact hf.comp hRead

theorem lintegral_crossoverSpatialPinCoordinateWeight_norm (k l W : ℕ) (hW : 0 < W)
    (ξ : F[k] → ℂ) (a : J[l] → ℂ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    (∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p‖
      ∂crossoverSpatialPinProductMeasure k l W) =
      ∫⁻ x, crossoverSpatialPhysicalFullStrictMass k l W x (crossoverSpatialPhysicalComplement x)
        z a ε ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0 := by
  intro ε z
  rw [lintegral_crossoverSpatialPinProductMeasure k l W _
    (measurable_crossoverSpatialPinCoordinateWeight k l W ξ a).norm.ennreal_ofReal]
  apply lintegral_congr
  intro x
  have h := crossoverSpatialMicroscopicPinMassOn_univ k l W hW x (crossoverSpatialPhysicalComplement x) ξ a
  unfold crossoverSpatialMicroscopicPinMassOn at h
  simp only [Measure.restrict_univ] at h
  exact h

set_option maxHeartbeats 12000000 in
theorem exists_eventually_lintegral_norm_crossoverSpatialPinCoordinateWeight_le (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ M : ℝ≥0∞, M≠⊤ ∧ ∀
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ),
    (∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B ∧ (∀ i, ‖a n i‖ ≤ K)) →
    ∀ᶠ n in atTop,
      (∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) (a n) p‖
        ∂crossoverSpatialPinProductMeasure k (l n) (W n))≤M := by
  let D₀ := ((k+1:ℝ)*(B+K))^2
  have hD₀ : 0 ≤ D₀ := sq_nonneg _
  obtain ⟨β,rMax,qMax,hβ,hrMax,hqMax,F,hF,HReg⟩ :=
    exists_eventually_crossoverSpatialCriticalRegularStrictTail_le k (A₀:=K) hD₀ hγ l W hl hW hWpos hRatio
  obtain ⟨r₀,r,q,_,_,_,hr,hq,hClip,HDef⟩ :=
    exists_tendsto_crossoverSpatialAllDefectMass_below_cutoffs k (A₀:=K) hD₀ hγ hβ hrMax hqMax
      l W hl hW hWpos hRatio
  refine ⟨F+1,ENNReal.add_ne_top.mpr ⟨hF,ENNReal.one_ne_top⟩,?_⟩
  intro ξ a hSource
  let V (n : ℕ) (x : X[k,l n]) := crossoverSpatialPhysicalComplement x
  let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let ε n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
  let z (n : ℕ) (j : F[k]) := (ε n:ℂ)*ξ n j
  let D (n : ℕ) := Matrix.diagonal (ξ n)
  have hScale (n : ℕ) : Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 := by
    refine ⟨?_,?_⟩
    · ext i j
      by_cases hij : i = j
      · subst j
        simp [z,D,Matrix.smul_apply,smul_eq_mul]
      · simp [D,Matrix.diagonal_apply_ne _ hij,Matrix.smul_apply]
    · have hWide : 0 < (l n+1:ℝ)*W n := mul_pos (by positivity) (Nat.cast_pos.mpr (hWpos n))
      unfold ε
      rw [inv_pow,Real.sq_sqrt hWide.le,mul_comm (W n:ℝ),mul_inv_cancel₀ hWide.ne']
  have hSrc : ∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧ (∀ i, ‖a n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀) :=
    hSource.mono fun n h ↦ ⟨(hScale n).1,(hScale n).2,h.2,
      fun i ↦ ginibreHilbertSchmidtSq_diagonal_sub_scalar_le (ξ n) (a n i) h.1 (h.2 i)⟩
  have hV : ∀ᶠ n in atTop, ∀ (x : X[k,l n]),
      let U := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (V n x)ᴴ*(V n x) = 1 ∧ (V n x)*(V n x)ᴴ+U*Uᴴ = 1 :=
    .of_forall fun _ x ↦ crossoverSpatialPhysicalComplement_grams x
  have hDef := HDef z D a ε hSrc V hV
  have hOne : ∀ᶠ n in atTop, (∫⁻ _ in (ginibreFrameClippingBox β : Set X[k,l n]), (1:ℝ≥0∞)^2 ∂μ n) ≤ 1 := by
    refine .of_forall fun n ↦ ?_
    rw [one_pow,lintegral_one,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)
  have hReg := HReg z D a ε hSrc V (hV.mono fun _ h x _ ↦ h x) (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) ENNReal.one_ne_top hOne
  filter_upwards [hDef.eventually_le_const (by simp : (0:ℝ≥0∞) < 1), hReg] with n hDn hRn
  rw [lintegral_crossoverSpatialPinCoordinateWeight_norm k (l n) (W n) (hWpos n) (ξ n) (a n)]
  let S := crossoverSpatialPositiveDefectDomain (k:=k) (l:=l n) r₀
  let full (x : X[k,l n]) := crossoverSpatialPhysicalFullStrictMass k (l n) (W n) x (V n x) (z n) (a n) (ε n)
  let bad (x : X[k,l n]) := crossoverSpatialPhysicalDefectStrictMass k (l n) (W n) x (V n x) (z n) (a n) (ε n) r q 0
  let reg (x : X[k,l n]) := crossoverSpatialPhysicalRegularStrictMass k (l n) (W n) x (V n x) (z n) (a n) (ε n) r q 0
  let regMax (x : X[k,l n]) :=
    crossoverSpatialPhysicalRegularStrictMass k (l n) (W n) x (V n x) (z n) (a n) (ε n) rMax qMax 0
  have hmReg : Measurable reg := measurable_crossoverSpatialPhysicalRegularStrictMass_microscopic
    (hWpos n) (V n) measurable_crossoverSpatialPhysicalComplement (ξ n) (a n) r q 0
  have hSplit : full = fun x ↦ reg x+bad x :=
    funext fun x ↦ crossoverSpatialPhysicalFullStrictMass_eq_regular_add_defect k (l n) (W n)
      x (V n x) (z n) (a n) (ε n) r q
  have hSub : Sᶜ ⊆ ginibreFrameClippingBox β := fun x hx ↦ hClip x (not_not.mp hx)
  have hRegBound : (∫⁻ x in Sᶜ, reg x ∂μ n) ≤ F := by
    have hb : (∫⁻ x in ginibreFrameClippingBox β, regMax x ∂μ n) ≤ F := by
      simpa only [one_mul, ENNReal.one_rpow, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, mul_one]
        using hRn 0
    exact (lintegral_mono fun x ↦ crossoverSpatialPhysicalRegularStrictMass_mono x (V n x) (z n) (a n)
      (ε n) hr hq le_rfl).trans ((lintegral_mono_set hSub).trans hb)
  have hSum : (∫⁻ x in S, full x ∂μ n) + (∫⁻ x in Sᶜ, bad x ∂μ n) ≤ 1 := hDn
  change (∫⁻ x, full x ∂μ n) ≤ F+1
  rw [← lintegral_add_compl full (measurableSet_crossoverSpatialPositiveDefectDomain r₀)]
  have he : (∫⁻ x in Sᶜ, full x ∂μ n) =
      (∫⁻ x in Sᶜ, reg x ∂μ n) + (∫⁻ x in Sᶜ, bad x ∂μ n) := by
    rw [hSplit,lintegral_add_left hmReg]
  rw [he, add_left_comm _ _ (∫⁻ x in Sᶜ, bad x ∂μ n)]
  exact add_le_add hRegBound hSum

theorem eventually_integrable_crossoverSpatialPinCoordinateWeight (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ)
    (hSource : ∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B ∧ (∀ i, ‖a n i‖ ≤ K)) :
    ∀ᶠ n in atTop, Integrable (crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) (a n))
      (crossoverSpatialPinProductMeasure k (l n) (W n)) := by
  obtain ⟨M,hM,H⟩ := exists_eventually_lintegral_norm_crossoverSpatialPinCoordinateWeight_le k
    hγ hK hB l W hl hW hWpos hRatio
  filter_upwards [H ξ a hSource] with n hn
  refine ⟨(measurable_crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) (a n)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr (hn.trans_lt hM.lt_top)⟩

end NHBandPoisson
