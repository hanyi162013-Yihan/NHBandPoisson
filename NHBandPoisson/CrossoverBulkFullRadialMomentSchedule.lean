module

public import NHBandPoisson.CrossoverBulkHardReferenceMoments
public import NHBandPoisson.CrossoverBulkRadialSectorTransport
public import NHBandPoisson.CrossoverBulkMicroscopicSourceBounds
public import NHBandPoisson.CrossoverBulkCompactHeatSchedule

/-! The full radial law and its exterior sector inherit the hard
Schur moment estimates in the Haar and positive reference coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "R[" l "]" => J[l]→M
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 4800000 in
theorem CrossoverBulkCompactChartData.exists_eventually_bulkHardFullRadialSchurFourthMoments_movingOffsets
    {δ τ εU : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : ℕ→F→ℂ) {V R₀ : ℝ} (hV : 0≤V) (hR₀ : 0≤R₀)
    (hD : ∀ᶠ n in atTop,‖d n‖≤V ∧ ginibreHilbertSchmidtSq (diagonal (d n))≤R₀)
    (ζ : G→M) (hζ : Measurable ζ) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z) (hεU : 0<εU) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d n i
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ ρ εMax eMax : ℝ,0<ρ ∧ 0<εMax ∧ 0<eMax ∧ eMax≤εU ∧
      ∃ K Kpos : ℝ≥0∞,K≠⊤ ∧ Kpos≠⊤ ∧
      ∃ E : ℕ→ℝ≥0∞,Tendsto E atTop (𝓝 0) ∧
      ∀ ε e : ℝ,0<ε → ε≤εMax → 0<e → e≤eMax →
        let R (n : ℕ) (D : Set (R[l n])) := (Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))).restrict
          D
        let U n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
          (crossoverBulkHardAngularLikelihood e (t n) (W n) (q n) ζ (Z n))
        let μ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
          (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n:ℝ))
        let N n (D : Set (R[l n])) := (R n D).prod ((U n).prod (μ n))
        let P n D := (complexUnitaryHaar F).prod (N n D)
        let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
        ∀ᶠ n in atTop,(μ n) univ≤Kpos ∧
          ∀ r : ℝ,(∫⁻ p,(ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r
            (x n p.2.2.2) p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1)))^4 ∂P n univ)≤
            ENNReal.ofReal (Real.exp (-r))*K ∧
            (∫⁻ p,(ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r
              (x n p.2.2.2) p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1)))^4
                ∂P n (crossoverWishartRadiusBadSet ρ))≤ENNReal.ofReal (Real.exp (-r))*(K*E n) := by
  intro q t γ σ z hK
  have hq n : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have hq₀ : ‖a₀‖^2<1 := by linarith only [hA,hδ]
  have hQ : Tendsto q atTop (𝓝 (‖a₀‖^2)) := ha.norm.pow 2
  have hW₀ n : 0<(W n:ℝ) := Nat.cast_pos.mpr (hW n)
  have hR' : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRatio
  obtain ⟨ht,hHeat,ht₀,hWt,hTime⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ l n+1) (fun n ↦ (W n:ℝ)) q hW₀ hWide hq₀ hQ
      (fun n ↦ (hq n).2.trans_lt (sub_lt_self _ hδ)) hR'
  let S := 3/(2*(1-‖a₀‖^2))
  have hT : 0<τ*S := mul_pos hτ (by unfold S; positivity)
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 (τ*S)) := by
    simpa only [Nat.cast_add,Nat.cast_one,S] using hTime
  obtain ⟨hSpectral,hR₁,hOff⟩ := eventually_crossoverBulkMicroscopicSource_bounds_movingOffsets l W hW hWide hδ hδ₁
    hτ hRatio a hBulk d hV (hD.mono fun _ h ↦ h.1)
  let D n := diagonal (d n)
  obtain ⟨ρ,εMax,eMax,hρ,hεMax,heMax,heMaxU,K,hKFin,E,hE,hEstimate⟩ :=
    hChart.exists_eventually_hardCanonicalSchurEnergyTail_pow_le_full_radial 4 hδ hδ₁ hτ hT
      (sq_nonneg ‖a₀‖) hR₀ hR₁ l W q t hl hW hWide hRatio ht ht₀ hTime' hWt hHeat hq hQ ζ hζ Z hZ hεU
  obtain ⟨m,hm,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q
    (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hq n).1) (fun n ↦ (hq n).2) hQ l W hl hW hWide hτ hRatio
  let Kpos := ENNReal.ofReal (m+1)
  have hKp : Kpos≠⊤ := ENNReal.ofReal_ne_top
  have hMass₀ := hMass.eventually_const_lt (ENNReal.ofReal_pos.mpr hm)
  have hMass₁ := hMass.eventually_le_const
    ((ENNReal.ofReal_lt_ofReal_iff (show 0<m+1 by positivity)).mpr (lt_add_one m))
  refine ⟨ρ,εMax,eMax,hρ,hεMax,heMax,heMaxU,Kpos*K,Kpos,ENNReal.mul_ne_top hKp hKFin,hKp,E,hE,?_⟩
  intro ε e hε hε' he he' R U μ N P x
  filter_upwards [hEstimate ε e hε hε' he he',hOff ρ hρ,hMass₀,hMass₁,hD] with n hn hoff hm₀ hm₁ hDn
  let A := crossoverBulkHardCanonicalSchurSectorReference k (l n) (W n) (q n) (t n) ε e ζ (Z n)
  let m₀ := ginibreFrameTrueTangentMeasure k (l n) (W n) (q n) univ
  let eqv := ginibreFrameQuadraticReadoutEquiv (k+1) (l n)
  have hTop : m₀≠⊤ := (hm₁.trans_lt hKp.lt_top).ne
  have hNe : m₀≠0 := hm₀.ne'
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure (Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))) := inferInstance
  let : IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) (t n) (l n)) :=
    isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : IsProbabilityMeasure (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)) :=
    isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let : SFinite (U n) := Measure.withDensity.instSFinite
  let : SFinite (μ n) := Measure.withDensity.instSFinite
  let : IsFiniteMeasure (ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)) := ⟨hTop.lt_top⟩
  let : ∀ D,SFinite (A D) := by
    intro D
    let A₀ := (ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)).restrict
      (ginibreFrameClippingBox ε)
    let : SFinite A₀ := by unfold A₀ ginibreFrameNormalizedTrueTangentMeasure; infer_instance
    change SFinite (A₀.prod ((R n D).prod (U n)))
    infer_instance
  let : ∀ D,SFinite (N n D) := fun D ↦ inferInstanceAs (SFinite ((R n D).prod ((U n).prod (μ n))))
  have hMap (D : Set (R[l n])) := map_crossoverBulkHardCanonicalSchurSectorReference_smul (k:=k)
    hδ hδ₁ (hq n).1 (hq n).2 (W n) (hW n) (ht n) ε e (hK n) ζ (Z n) D hNe hTop
  have hPos : μ n univ≤Kpos := by
    unfold μ
    rw [← map_crossoverBulkPositiveClippedReferenceDensity (k:=k) hδ hδ₁ (hq n).1 (hq n).2
      (W n) (hW n) ε (hK n),Measure.map_apply eqv.measurable MeasurableSet.univ,preimage_univ]
    exact (Measure.restrict_le_self univ).trans hm₁
  refine ⟨hPos,fun r ↦ ?_⟩
  obtain ⟨hσ,hD⟩ := hSpectral n
  have hTail (u : G) := hn.2 (a n) (hBulk n) (z n) (fun i ↦ (hoff.2.2.2 i).1)
    _ hoff.1 hoff.2.1 (fun i ↦ (hoff.2.2.2 i).2) hoff.2.2.1 (D n) (σ n) hσ hDn.2 hD
      (fun _ ↦ u) r
  let tail (p : X[l n]×R[l n]×Y[l n]) (u : G) :=
    (ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r p.1 p.2.1
      (ginibreClosedHeightReadout u (γ n p.2.2)))^4
  let c := ENNReal.ofReal (Real.exp (-r))
  have hc : ENNReal.ofReal (Real.exp ((4:ℕ) * (-r/4)))=c := by
    simp only [Nat.cast_ofNat,c,show (4:ℝ)*(-r/4)=-r by ring]
  have hFull (u : G) : (∫⁻ p,tail p u ∂A univ)≤c*K := by
    rw [← hc]
    exact (hTail u).1
  have hBad (u : G) : (∫⁻ p,tail p u ∂A (crossoverWishartRadiusBadSet ρ))≤c*(K*E n) := by
    rw [← hc]
    exact (hTail u).2
  refine ⟨?_,?_⟩
  · exact (crossoverBulkHardSchurMoment_of_reference (N n univ) (A univ) m₀ (hMap univ) (a n) (z n) _ r
      (Z n) (hZ n) 4 hFull).trans
        ((mul_le_mul' (show m₀≤Kpos from hm₁) le_rfl).trans_eq (by unfold c; ac_rfl))
  · let B := (crossoverWishartRadiusBadSet ρ : Set (R[l n]))
    exact (crossoverBulkHardSchurMoment_of_reference (N n B) (A B) m₀ (hMap B) (a n) (z n) _ r
      (Z n) (hZ n) 4 hBad).trans
        ((mul_le_mul' (show m₀≤Kpos from hm₁) le_rfl).trans_eq (by unfold c; ac_rfl))

set_option maxHeartbeats 4800000 in
theorem CrossoverBulkCompactChartData.exists_eventually_bulkHardFullRadialSchurFourthMoments
    {δ τ εU : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : F→ℂ)
    (ζ : G→M) (hζ : Measurable ζ) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z) (hεU : 0<εU) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d i
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ ρ εMax eMax : ℝ,0<ρ ∧ 0<εMax ∧ 0<eMax ∧ eMax≤εU ∧
      ∃ K Kpos : ℝ≥0∞,K≠⊤ ∧ Kpos≠⊤ ∧
      ∃ E : ℕ→ℝ≥0∞,Tendsto E atTop (𝓝 0) ∧
      ∀ ε e : ℝ,0<ε → ε≤εMax → 0<e → e≤eMax →
        let R (n : ℕ) (D : Set (R[l n])) := (Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))).restrict
          D
        let U n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
          (crossoverBulkHardAngularLikelihood e (t n) (W n) (q n) ζ (Z n))
        let μ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
          (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n:ℝ))
        let N n (D : Set (R[l n])) := (R n D).prod ((U n).prod (μ n))
        let P n D := (complexUnitaryHaar F).prod (N n D)
        let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
        ∀ᶠ n in atTop,(μ n) univ≤Kpos ∧
          ∀ r : ℝ,(∫⁻ p,(ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r
            (x n p.2.2.2) p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1)))^4 ∂P n univ)≤
            ENNReal.ofReal (Real.exp (-r))*K ∧
            (∫⁻ p,(ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r
              (x n p.2.2.2) p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1)))^4
                ∂P n (crossoverWishartRadiusBadSet ρ))≤ENNReal.ofReal (Real.exp (-r))*(K*E n) :=
  hChart.exists_eventually_bulkHardFullRadialSchurFourthMoments_movingOffsets
    hδ hδ₁ hτ a a₀ ha hA hBulk l W hl hW hWide hRatio (fun _ ↦ d)
    (norm_nonneg _) (ginibreHilbertSchmidtSq_nonneg' _) (.of_forall fun _ ↦ ⟨le_rfl,le_rfl⟩)
    ζ hζ Z hZ hεU

end NHBandPoisson
