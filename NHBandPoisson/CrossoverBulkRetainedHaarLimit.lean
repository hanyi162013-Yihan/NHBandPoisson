module

public import NHBandPoisson.CrossoverBulkRetainedContinuum
public import NHBandPoisson.CrossoverBulkCanonicalHeatCoarea
public import NHBandPoisson.CrossoverBulkCanonicalHeatGramLimit

/-! The finite retained Haar divided density converges, in microscopic
units, to the continuum functional at the effective bulk aspect ratio. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "S" => FlagLowerEntry (k+1)→ℂ
local notation "CompactPath" => C(unitInterval,EuclideanSpace ℂ (F×F))
local notation "PositivePath" => (C(unitInterval,F→ℝ)×C(unitInterval,F→F→ℂ))
local notation "P[" l "]" => G×((J[l]→M)×(Y[l]×(Fin l→HermitianMatrixCoordinates (k+1))))

set_option maxHeartbeats 19000000 in
theorem exists_tendsto_crossoverBulkRetainedHaarDivided_microScale_with_radius_common_factor
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    let hT₀ : 0<τ₀/(2/3) := div_pos hτ₀ (by norm_num)
    let B := crossoverCenterCompactBridge k hT₀
    let A := crossoverCholeskyEndpointBridge hT₀ (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let H := complexUnitaryHaar F
    let η := crossoverMicroscopicStrictSchurMeasure k
    let μ₀ := (H.prod η).prod ((B:Measure CompactPath).prod (A:Measure PositivePath))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ v : ℂ,v≠0 ∧ ∀ (d : F→ℂ) (_ : (diagonal d).trace=0) (RMax : ℝ),0<RMax →
    ∃ rGram R b : ℝ,0<rGram ∧ 0<R ∧ R≤RMax ∧ 0<b ∧
      (∀ᶠ n in atTop,MeasurableSet (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)) ∧
      ∀ (m : ℕ→ℕ)
        (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
        (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
        let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d i)
        let χ n := crossoverBulkAngularHeightCutoff (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)
        Tendsto (fun n ↦ ginibreSchurHaarTranslatedDividedValue (e n) (i₀ n) (z n) rGram (χ n)/
          (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop
          (𝓝 (v*(∫ x,crossoverCenterContinuumWindingSource d x*crossoverCenterContinuumBorderAt τ₀ d x ∂μ₀))) := by
  intro l W p q τ₀ hτ₀ hT₀ B A H η μ₀ hK
  let t n := crossoverBulkCompactHeatStep (W n:ℝ) (q n)
  let qMax := 1-δ
  have hqMax₀ : 0≤qMax := sub_nonneg.mpr hδ₁
  have hqMax₁ : qMax<1 := sub_lt_self _ hδ
  have hq n : q n∈Icc (0:ℝ) qMax := ⟨sq_nonneg _,by unfold q qMax; linarith only [hBulk n]⟩
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hLn n : 3≤l n+1 := by have := hSize n; unfold l; omega
  have hW n : 0<W n := Nat.succ_pos _
  have hp n : 0<p n := Nat.sub_pos_of_lt (hRank n)
  have hWp n : k+1+p n=W n := Nat.add_sub_of_le (hRank n).le
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr)
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hRat' : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRat
  have hQ : Tendsto q atTop (𝓝 (‖a₀‖^2)) := ha.norm.pow 2
  have hq₀ : ‖a₀‖^2<1 := by linarith only [hδ,hA]
  obtain ⟨ht,_,ht₀,_,hTime⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ l n+1) (fun n ↦ (W n:ℝ)) q (fun n ↦ Nat.cast_pos.mpr (hW n)) hWide
    hq₀ hQ (fun n ↦ (hq n).2.trans_lt hqMax₁) hRat'
  obtain ⟨εU,ζ,Z,bSmall,c,cP,cU,hεU,hζ,hZ,hSmall,hSmall₀,hcP,hcU,hChart,HLim⟩ :=
    exists_crossoverBulkHeat_rawSchurSource_strict_haar_limit_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio hK
  let v₀ := Complex.exp c*(Real.exp (τ*(k+1:ℝ)*( (k+1:ℝ)*
    (crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re)^2/2):ℂ)*(cU:ℂ)*(cP:ℂ)
  let T₀ := τ*(3/(2*(1-‖a₀‖^2)))
  have hT : 0<T₀ := mul_pos hτ (div_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hq₀)))
  let v := (crossoverCompactTangentReturnFactor (k+1) T₀:ℂ)*v₀
  have hv : v≠0 := by
    apply mul_ne_zero
    · apply Complex.ofReal_ne_zero.mpr
      rw [crossoverCompactTangentReturnFactor_eq_heatRatio _ hT]
      exact (div_pos (ginibreUnitarySpectralHeatPeak_pos _ _ hT) (ginibreHeatGaussianPrefactor_pos _ _ hT)).ne' 
    · unfold v₀
      apply mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')) (Complex.ofReal_ne_zero.mpr hcU.ne'))
      exact Complex.ofReal_ne_zero.mpr (by exact_mod_cast hcP.ne')
  refine ⟨v,hv,?_⟩
  intro d hd RMax hRMax
  obtain ⟨εPMax,ρ,bMax,hεPMax,hρ,hbMax,hbMaxU,hLim⟩ := HLim d hd
  obtain ⟨ε₁,b₁,hε₁,hb₁,_,hGram⟩ := hChart.exists_crossoverBulkCanonicalHeatGramLimit
    hδ hδ₁ hτ a a₀ ha hA hBulk l W hl hW hWide hRat d hd ζ hζ Z hZ hεU hK
  obtain ⟨Θ,hΘ,hSupp⟩ := exists_ginibreTranslatedSchur_supportBounds hqMax₁ (k+1) (Nat.succ_pos k)
  obtain ⟨R₁,hR₁,hReg⟩ := exists_crossoverBulkPhysicalAngularChart_subset_regular (k:=k) (sq_pos_of_pos hΘ)
  obtain ⟨R₂,hR₂,hUnits⟩ := exists_crossoverBulkPhysicalAngularChart_radialUnits (k:=k) hqMax₁
  obtain ⟨R,b₂,hR,hR',hb₂,hb₂U,hHaar⟩ := hChart.exists_signedHardHaarWeightData (p:=p)
    hεU hζ hZ hqMax₀ hqMax₁ hq ht ht₀ (.of_forall hLn) (lt_min hRMax (lt_min hR₁ hR₂))
  let b := min bMax (min b₁ b₂)
  let ε := min εPMax ε₁
  have hb : 0<b := lt_min hbMax (lt_min hb₁ hb₂)
  have hε : 0<ε := lt_min hεPMax hε₁
  have hbL : b≤bMax := min_le_left _ _
  have hbG : b≤b₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hbH : b≤b₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨rGram,hrGram,hIn⟩ := exists_ginibreFrameNormalizedGram_incrementChart_subset_clippingBox hε k
  let AR n := crossoverBulkPhysicalAngularChart k (l n) (q n) R b
  have hAmeas : ∀ᶠ n in atTop,MeasurableSet (AR n) := (hHaar b hb hbH).mono fun n hn ↦ hn.1
  let I₀ := ∫ x,crossoverCenterContinuumWindingSource d x*crossoverCenterContinuumBorderAt τ₀ d x ∂μ₀
  refine ⟨rGram,R,b,hrGram,hR,hR'.trans (min_le_left _ _),hb,hAmeas,?_⟩
  intro m e i₀ z χ
  let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
  let ν n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
    (crossoverBulkHardAngularLikelihood b (t n) (W n) (q n) ζ (Z n))
  let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
    (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n:ℝ))
  let N n := H.prod ((μ n).prod ((ν n).prod (κ n)))
  let D n := crossoverBulkHeatGramSector (k:=k) (l:=l n) rGram
  let f n (x : P[l n]) := Complex.exp ((((W n:ℝ)/((W n:ℝ)-(k+1:ℕ)):ℝ):ℂ)*
      crossoverBulkCanonicalHeatExponent (Z n) (a n) d (W n:ℝ) x)*
    crossoverBulkCanonicalHeatDeterminant (Z n) (a n) d (W n:ℝ) x
  obtain ⟨_,_,_,_,_,_,_,hOrbital⟩ := hLim ε b hε (min_le_left _ _) hb hbL
  have hU n : ν n=((ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
      (crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n))).restrict
        (crossoverRetainedAngularChart b) :=
    withDensity_crossoverBulkHardAngularLikelihood_eq_restrict (hbL.trans hbMaxU) _ _ _ _ _ _
  have hOrb : Tendsto (fun n ↦ ∫ x,crossoverBulkCanonicalOrbitalMark (Z n) (a n) d (W n:ℝ) x ∂N n)
      atTop (𝓝 (v₀*I₀)) := by
    refine hOrbital.congr fun n ↦ ?_
    unfold N
    rw [hU]
  obtain ⟨hI,hF⟩ := hGram ε b rGram hε (min_le_right _ _) hb hbG hrGram hOrb
  have hRet : Tendsto (fun n ↦ (crossoverCompactTangentReturnFactor (k+1) ((l n+1:ℝ)*t n):ℂ)) atTop
      (𝓝 (crossoverCompactTangentReturnFactor (k+1) T₀:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_crossoverCompactTangentReturnFactor (k+1) hT (fun n ↦ (l n+1:ℝ)*t n)
        (by simpa only [Nat.cast_add,Nat.cast_one] using hTime))
  have Hlimit := hRet.mul hF
  rw [← mul_assoc] at Hlimit
  refine Hlimit.congr' ?_
  obtain ⟨m₁,hm₁,hM₁⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q
    (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hq n).1) (fun n ↦ (hq n).2)
    hQ l W hl hW hWide hτ hRat
  obtain ⟨m₀,hm₀,hM₀⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k (fun _ ↦ 0)
    (q₀:=0) le_rfl hδ hδ₁ (fun _ ↦ le_rfl) (fun _ ↦ hqMax₀)
    tendsto_const_nhds l W hl hW hWide hτ hRat
  obtain ⟨_,_,hSpec⟩ := eventually_crossoverBulkMicroscopicSource_bounds l W hW hWide hδ hδ₁ hτ hRat a hBulk d
  filter_upwards [hHaar b hb hbH,hI,hM₁.eventually_const_lt (ENNReal.ofReal_pos.mpr hm₁),
    hM₁.eventually_lt_const ENNReal.ofReal_lt_top,hM₀.eventually_const_lt (ENNReal.ofReal_pos.mpr hm₀),
    hM₀.eventually_lt_const ENNReal.ofReal_lt_top,hWide.eventually_ge_atTop (4*(k+1:ℝ)/3+1),hSpec Θ hΘ]
    with n hn hi hm₁₀ hm₁₁ hm₀₀ hm₀₁ hw hz
  obtain ⟨hAn,hc₀,hc₁,D₀,hD,hDoff,hDon,hMap,hPhase⟩ := hn
  let hWidth := hWp n
  let E := @ginibreProductExponential (k+1) J[l n] _
  let c₀ := crossoverBulkRetainedAngularCoefficient (k+1) (l n) (q n) (t n)
  have hHaarMap : (ginibreClosedHaarIncrementMeasure (k+1) (l n)).withDensity D₀=c₀ • (ν n).map (E ∘ Z n) := by
    simpa only [hWidth] using hMap
  have hDon' : ∀ y∈AR n,ginibreOrderedFinProduct y=1 → ∀ u₀ : G,
      let B₀ := ginibreRingOrdinaryAngularFactor (W n:ℝ) (p n) (q n) (ginibreClosedHeightReadout u₀ y)
      D₀ y=ENNReal.ofReal ‖B₀‖ ∧ B₀≠0 := by simpa only [hWidth] using hDon
  have hPhase₀ : ∀ᵐ y ∂ν n,E (Z n y)∈AR n ∧ ginibreOrderedFinProduct (E (Z n y))=1 ∧ ∀ u₀ : G,
      ginibreRingOrdinaryAngularPhase (W n:ℝ) (p n) (q n) (ginibreClosedHeightReadout u₀ (E (Z n y)))=
        compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n:ℝ)
          (q n) (ginibreCyclicCoordinateMatrix (Z n y))).im := by
    unfold ν
    rw [← hWidth]
    exact hPhase.mono fun _ h ↦ ⟨h.1,h.2.2⟩
  have hUnit : ∀ᵐ y ∂ν n,∀ u₀ : G,∀ i,IsUnit
      (ginibreRingRadialAngularFactor (ginibreClosedHeightReadout u₀ (E (Z n y))) i).det := by
    filter_upwards [hPhase₀] with y hy
    intro u₀ i
    apply hUnits (l n) (hLn n) (q n) R b (hq n).1 (hq n).2 ((hR'.trans (min_le_right _ _)).trans (min_le_right _ _)) _ _ i
    rw [ginibreCyclicHeightIncrements_readout u₀ _ hy.2.1]
    exact hy.1
  let σ := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
  let ε₀ := σ*(‖d‖+1)
  have hz₀ i : ‖z n i‖≤1 := (hz.2.2.2 i).1
  have hz₁ i : ‖z n i-a n‖≤min Θ ε₀ := le_min ((hz.2.2.2 i).2.trans hz.2.1) (hz.2.2.2 i).2
  let C := (ginibreWishartTiltMass (W n:ℝ) (k+1) (p n)).toReal^(l n+1)*
    Real.exp ((l n+1:ℝ)*((W n:ℝ)*((k+1:ℝ)*q n+4*(k+1:ℝ)^5*ε₀)+(k+1:ℝ)*Real.log 2))
  have hC : 0≤C := by unfold C; positivity
  have hSupp₀ (y : Y[l n]) (hy : χ n y≠0) :
      (∀ i,‖ginibreRingRadialShift (z n) y i‖≤2) ∧
        ‖ginibreRingRadialReplacementPrefactor (W n:ℝ) (p n) (z n) y‖≤C := by
    have hyA : ginibreCyclicHeightIncrements y∈AR n := by
      by_contra h
      apply hy
      exact indicator_of_notMem h _
    have h := hSupp (n:=p n) (hLn n) (z n) (a n) hz₀ (hq n).2 hz.1 hz₁ le_rfl y
      (hReg (l n) (q n) R b ((hR'.trans (min_le_right _ _)).trans (min_le_left _ _)) y hyA)
    simpa only [hWidth,Nat.cast_add,Nat.cast_one,C,q] using h
  have hNw : 4*(k+1:ℝ)/3+1≤((k+1+p n:ℕ):ℝ) := hWidth.symm ▸ hw
  let : IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) (t n) (l n)) :=
    isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : SFinite (ν n) := Measure.withDensity.instSFinite
  have hFin := ginibreHaarTranslatedDividedValue_eq_canonicalFullWishartHeat (e n) (i₀ n) (hLn n)
    (a n) d hd hδ hδ₁ (hq n).2 hNw (hp n) ε rGram (hIn (l n))
    (show (ginibreCyclicComplexRowCovariance (l n) (q n) ((k+1+p n:ℕ):ℝ)).PosDef from hWidth.symm ▸ hK n)
    (AR n) hAn (Z n) (hZ n) (ν n) D₀ hD hDoff
    (hWidth.symm ▸ hm₁₀.ne') (hWidth.symm ▸ hm₁₁.ne) hc₀ hc₁ hC
  have hFin' := hFin
    (by simpa only [hWidth] using hDon') (by simpa only [hWidth] using hHaarMap)
    (by simpa only [hWidth,E,Function.comp_apply,q,l] using (hPhase₀.mono fun _ h ↦ h.2.2))
    (by simpa only [hWidth,E,Function.comp_apply,q,l] using hUnit)
    (by simpa only [hWidth] using hz₀)
    (by simpa only [hWidth] using (fun y hy ↦ (hSupp₀ y hy).1))
    (by simpa only [hWidth] using (fun y hy ↦ (hSupp₀ y hy).2))
    (by simpa only [hWidth] using hi)
  have hCoeff := crossoverBulkUnnormalizedOrbitalPrefactor_mul_retainedCoefficient_eq_microScale
    k (l n) (p n) (hp n) (hWidth.symm ▸ hm₀₀.ne') (hWidth.symm ▸ hm₀₁.ne)
    (hq n).1 hδ hδ₁ (hq n).2
  have hCoefficient : crossoverBulkUnnormalizedOrbitalPrefactor k (l n) (p n) (q n)*c₀.toReal=
    ginibreMicroscopicDividedScale (k+1) (W n*(l n+1))*crossoverCompactTangentReturnFactor (k+1)
      ((l n+1:ℝ)*t n) := by simpa only [hWidth,c₀,t] using hCoeff
  have hEq : ginibreSchurHaarTranslatedDividedValue (e n) (i₀ n) (z n) rGram (χ n) =
      ((crossoverBulkUnnormalizedOrbitalPrefactor k (l n) (p n) (q n)*c₀.toReal:ℝ):ℂ)*
        (∫ x in D n,f n x ∂N n) := by simpa only [hWidth] using hFin'
  rw [hEq,hCoefficient,Complex.ofReal_mul]
  have hScale : (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (ginibreMicroscopicDividedScale_pos _ (Nat.mul_pos (hW n) (Nat.succ_pos _))).ne'
  field_simp [hScale] <;> rfl

set_option maxHeartbeats 19000000 in
theorem exists_tendsto_crossoverBulkRetainedHaarDivided_microScale_with_radius
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (d : F→ℂ) (hd : (diagonal d).trace=0) {RMax : ℝ} (hRMax : 0<RMax) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    let hT₀ : 0<τ₀/(2/3) := div_pos hτ₀ (by norm_num)
    let B := crossoverCenterCompactBridge k hT₀
    let A := crossoverCholeskyEndpointBridge hT₀ (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let H := complexUnitaryHaar F
    let η := crossoverMicroscopicStrictSchurMeasure k
    let μ₀ := (H.prod η).prod ((B:Measure CompactPath).prod (A:Measure PositivePath))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ rGram R b : ℝ,0<rGram ∧ 0<R ∧ R≤RMax ∧ 0<b ∧
      (∀ᶠ n in atTop,MeasurableSet (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)) ∧
      ∃ v : ℂ,v≠0 ∧ ∀ (m : ℕ→ℕ)
        (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
        (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
        let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d i)
        let χ n := crossoverBulkAngularHeightCutoff (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)
        Tendsto (fun n ↦ ginibreSchurHaarTranslatedDividedValue (e n) (i₀ n) (z n) rGram (χ n)/
          (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop
          (𝓝 (v*(∫ x,crossoverCenterContinuumWindingSource d x*crossoverCenterContinuumBorderAt τ₀ d x ∂μ₀))) := by
  intro l W p q τ₀ hτ₀ hT₀ B A H η μ₀ hK
  obtain ⟨v,hv,H⟩ := exists_tendsto_crossoverBulkRetainedHaarDivided_microScale_with_radius_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRank hRatio hK
  obtain ⟨rGram,R,b,hrGram,hR,hRM,hb,hMeas,hLim⟩ := H d hd RMax hRMax
  exact ⟨rGram,R,b,hrGram,hR,hRM,hb,hMeas,v,hv,hLim⟩


theorem exists_tendsto_crossoverBulkRetainedHaarDivided_microScale
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (d : F→ℂ) (hd : (diagonal d).trace=0) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    let hT₀ : 0<τ₀/(2/3) := div_pos hτ₀ (by norm_num)
    let B := crossoverCenterCompactBridge k hT₀
    let A := crossoverCholeskyEndpointBridge hT₀ (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let H := complexUnitaryHaar F
    let η := crossoverMicroscopicStrictSchurMeasure k
    let μ₀ := (H.prod η).prod ((B:Measure CompactPath).prod (A:Measure PositivePath))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ rGram R b : ℝ,0<rGram ∧ 0<R ∧ 0<b ∧
      (∀ᶠ n in atTop,MeasurableSet (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)) ∧
      ∃ v : ℂ,v≠0 ∧ ∀ (m : ℕ→ℕ)
        (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
        (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
        let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d i)
        let χ n := crossoverBulkAngularHeightCutoff (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)
        Tendsto (fun n ↦ ginibreSchurHaarTranslatedDividedValue (e n) (i₀ n) (z n) rGram (χ n)/
          (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop
          (𝓝 (v*(∫ x,crossoverCenterContinuumWindingSource d x*crossoverCenterContinuumBorderAt τ₀ d x ∂μ₀))) := by
  intro l W p q τ₀ hτ₀ hT₀ B A H η μ₀ hK
  obtain ⟨rGram,R,b,hrGram,hR,_,hb,hMeas,v,hv,hLimit⟩ :=
    exists_tendsto_crossoverBulkRetainedHaarDivided_microScale_with_radius
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRank hRatio d hd zero_lt_one hK
  exact ⟨rGram,R,b,hrGram,hR,hb,hMeas,v,hv,hLimit⟩

end NHBandPoisson
