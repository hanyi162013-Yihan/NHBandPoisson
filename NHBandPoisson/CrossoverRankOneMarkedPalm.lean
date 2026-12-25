module

public import NHBandPoisson.CrossoverRankOneMarkedCoarea
public import NHBandPoisson.CrossoverRankOneSpectralDensity

/-! The one-point Palm measure from the marked Schur coarea,
and the agreement of its finite lattice profile with eigenline block masses. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneLatticeProfileOfMasses (s : J → ℝ) : P :=
  crossoverRankOneLatticeMassFromProfile (l+1) (crossoverRankOneSchurLogProfile s)

theorem measurable_crossoverRankOneLatticeProfileOfMasses :
    Measurable (crossoverRankOneLatticeProfileOfMasses (l:=l)) :=
  (measurable_crossoverRankOneLatticeMassFromProfile (by omega : 0<l+1)).comp
    (measurable_crossoverRankOneSchurLogProfile l)

theorem crossoverRankOneLatticeProfileOfMasses_at_site (s : J → ℝ)
    (hs : ∀ i, 0<s i) (hSum : (∑ i,s i)=1) (i : J) :
    crossoverRankOneLatticeProfileOfMasses s (quadraticRingSiteTime i) = (l+1:ℝ)*s i := by
  let b : RingIncrements (l+1) :=
    ⟨logMassIncrements (Real.log ∘ s),sum_logMassIncrements _⟩
  let f := ringIncrementPathReadout (l+1) 1 b
  have hf : f 1=f 0 := by unfold f; rw [ringIncrementPathReadout_one,ringIncrementPathReadout_zero]
  unfold crossoverRankOneLatticeProfileOfMasses crossoverRankOneSchurLogProfile
  change crossoverRankOneLatticeMassFromProfile (l+1) (unitIntervalNormalizedExponentialPath 1 f)
    (quadraticRingSiteTime i)=_
  rw [crossoverRankOneLatticeMassFromProfile_eq_of_periodic_log f hf]
  exact crossoverRankOneLatticeMassFromLog_at_site b i |>.trans
    (by simpa only [Nat.cast_succ] using crossoverRankOnePhysicalMass_logMassIncrements s hs hSum i)

theorem ae_crossoverRankOneLatticeProfileOfEigenline_at_site (l k : ℕ) :
    ∀ᵐ A ∂matrixLaw (1+k) (l+1), ∀ (j : BandEigenvalueIndex (1+k) (l+1)) (i : Fin (l+1)),
      crossoverRankOneLatticeProfileOfMasses (markedBlockMass (orderedRightLine A j)) (quadraticRingSiteTime i)=
        (l+1:ℝ)*markedBlockMass (orderedRightLine A j) i := by
  have hPos : 0<(l+1)*(1+k) := by positivity
  have h := Nat.sub_add_cancel (Nat.succ_le_of_lt hPos)
  have hm : 1+((l+1)*(1+k)-1)=((l+1)*(1+k)-1)+1 := Nat.add_comm _ _
  filter_upwards [ae_crossoverRankOneMarkedBlockMass_pos h.symm hm,
    ae_charpoly_separable (ℓ:=l+1) (by omega : 0<1+k)] with A hMass hA
  intro j i
  exact crossoverRankOneLatticeProfileOfMasses_at_site _ (hMass j)
    (sum_markedBlockMass_orderedRightLine_eq_one hA j) i

def crossoverRankOneHaarLatticeProfileMeasure (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) : Measure P :=
  ((complexUnitaryHaar R).withDensity (crossoverRankOneHaarProfileWeight d q a)).map
    (crossoverRankOneLatticeProfileOfMasses ∘ crossoverRankOneSchurBlockMass d)

def crossoverRankOneHaarLatticePalmMeasure (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) : Measure P :=
  let μ := crossoverRankOneHaarLatticeProfileMeasure d q a
  (μ univ)⁻¹ • μ

theorem lintegral_crossoverRankOneHaarLatticeProfileMeasure
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ)
    {g : P → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p,g p ∂crossoverRankOneHaarLatticeProfileMeasure d q a)=
      ∫⁻ u, crossoverRankOneHaarProfileWeight d q a u *
        g (crossoverRankOneLatticeProfileOfMasses (crossoverRankOneSchurBlockMass d u)) ∂complexUnitaryHaar R := by
  let f := crossoverRankOneLatticeProfileOfMasses ∘ crossoverRankOneSchurBlockMass d
  have hf : Measurable f := measurable_crossoverRankOneLatticeProfileOfMasses.comp
    (measurable_crossoverRankOneSchurBlockMass d)
  unfold crossoverRankOneHaarLatticeProfileMeasure
  rw [lintegral_map hg hf]
  change (∫⁻ u,(g ∘ f) u ∂(complexUnitaryHaar R).withDensity (crossoverRankOneHaarProfileWeight d q a))=_
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurable_crossoverRankOneHaarProfileWeight d q a) (hg.comp hf)]
  rfl

theorem crossoverRankOneHaarLatticeProfileMeasure_univ
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    crossoverRankOneHaarLatticeProfileMeasure d q a univ =
      ∫⁻ u,crossoverRankOneHaarProfileWeight d q a u ∂complexUnitaryHaar R := by
  have h := lintegral_crossoverRankOneHaarLatticeProfileMeasure d q a
    (measurable_const (a:=(1:ℝ≥0∞)))
  simpa only [lintegral_const,mul_one,one_mul] using h

theorem isProbabilityMeasure_crossoverRankOneHaarLatticePalmMeasure_of_density_ne_zero
    (l k : ℕ) (a : ℂ) (ha : crossoverRankOneSpectralDensity l k a≠0) :
    let d := crossoverRankOneRingLayout l k
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    IsProbabilityMeasure (crossoverRankOneHaarLatticePalmMeasure d q a) := by
  intro d q
  let μ := crossoverRankOneHaarLatticeProfileMeasure d q a
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+(crossoverRankOneRingSize l k-1)) 1)
  have h := schurFlagHaarPhysicalDensity_rankOne_eq_lintegral d q a
  have hEq : crossoverRankOneSpectralDensity l k a=(c*μ univ).toReal := by
    have h' := congrArg ENNReal.toReal h
    change crossoverRankOneSpectralDensity l k a =
      (c * ∫⁻ u,crossoverRankOneHaarProfileWeight d q a u ∂complexUnitaryHaar _).toReal at h'
    rwa [← crossoverRankOneHaarLatticeProfileMeasure_univ] at h'
  rw [hEq,ENNReal.toReal_mul] at ha
  have hMass : (μ univ).toReal≠0 := (mul_ne_zero_iff.mp ha).2
  have h₀ : μ univ≠0 := by
    intro hz
    exact hMass (by rw [hz,ENNReal.toReal_zero])
  have hTop : μ univ≠⊤ := by
    intro hz
    exact hMass (by rw [hz,ENNReal.toReal_top])
  constructor
  change ((μ univ)⁻¹ • μ) univ=1
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h₀ hTop]

theorem integral_crossoverRankOneHaarLatticeProfileMeasure
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ)
    {g : P → ℂ} (hg : Measurable g)
    (hFin : ∀ᵐ u ∂complexUnitaryHaar R, crossoverRankOneHaarProfileWeight d q a u<⊤) :
    (∫ p,g p ∂crossoverRankOneHaarLatticeProfileMeasure d q a)=
      crossoverRankOneHaarProfileIntegral d q a 0
        (g ∘ crossoverRankOneLatticeMassFromProfile (l+1)) := by
  let f := crossoverRankOneLatticeProfileOfMasses ∘ crossoverRankOneSchurBlockMass d
  have hf : Measurable f := measurable_crossoverRankOneLatticeProfileOfMasses.comp
    (measurable_crossoverRankOneSchurBlockMass d)
  unfold crossoverRankOneHaarLatticeProfileMeasure
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  change (∫ u,(g ∘ f) u ∂(complexUnitaryHaar R).withDensity (crossoverRankOneHaarProfileWeight d q a))=_
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_crossoverRankOneHaarProfileWeight d q a) hFin]
  simp only [crossoverRankOneHaarProfileIntegral,crossoverRankOneHaarProfileWeight,
    crossoverRankOneLatticeProfileOfMasses,Complex.real_smul,f,Function.comp_apply]

/-- The spectral count weighted by a profile test has the Haar profile
measure as its finite density in the spectral variable. -/
theorem lintegral_crossoverRankOneLatticeProfileCount_eq
    {n : ℕ} (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (g : ℂ × P → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hm
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    (∫⁻ A : BandMatrix (1+k) (l+1), ∑ j : BandEigenvalueIndex (1+k) (l+1),
      g (orderedEigenvalues A j,crossoverRankOneLatticeProfileOfMasses (markedBlockMass (orderedRightLine A j)))
        ∂matrixLaw (1+k) (l+1)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ a : ℂ, ∫⁻ p,g (a,p) ∂crossoverRankOneHaarLatticeProfileMeasure d q a := by
  intro d q
  let G (p : ℂ × (J → ℝ)) := g (p.1,crossoverRankOneLatticeProfileOfMasses p.2)
  have hG : Measurable G := hg.comp
    (measurable_fst.prodMk (measurable_crossoverRankOneLatticeProfileOfMasses.comp measurable_snd))
  have h := lintegral_crossoverRankOneMarkedCoarea h hm G hG
  refine h.trans ?_
  apply congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) * ·)
  apply lintegral_congr
  intro a
  exact (lintegral_crossoverRankOneHaarLatticeProfileMeasure d q a
    (hg.comp (measurable_const.prodMk measurable_id))).symm

theorem ae_crossoverRankOneHaarProfileWeight_lt_top
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    ∀ᵐ u ∂complexUnitaryHaar R, crossoverRankOneHaarProfileWeight d q a u<⊤ := by
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let z : Fin 1 → ℂ := fun _ ↦ a
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q),
    ae_schurFlagRingBlockMass_posDef d (by omega) (by omega)] with u hV hMass
  have hDet : schurFlagHaarDetMoment S q σ u z 0≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (schurFlagComplementGaussianMoment_ne_top S q σ)
      ENNReal.ofReal_ne_top) (schurFlagHaarDetMoment_le_poly_cost d q (by omega) σ u z 0 hV)
  unfold crossoverRankOneHaarProfileWeight schurFlagHaarDividedWeight
  rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d q (by omega : 0<1+k) _ _ hV]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hDet)

set_option maxHeartbeats 2100000 in
/-- The normalized coarea mark converges to the shifted Brownian
bridge profile in Theorem 16.1. -/
theorem tendsto_crossoverRankOneHaarLatticePalmMeasure_test
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (g : P → ℂ) (hg : Continuous g) {M : ℝ} (hM : 0≤M) (hBd : ∀ p, ‖g p‖≤M) :
    let T := (3*τ/(2*(1-‖a₀‖^2))).toNNReal
    let d (n : ℕ) := crossoverRankOneRingLayout (l n) (k n)
    let q (n : ℕ) := schurFlagRingPivots (d n) (by omega : 1≤1+k n)
    Tendsto (fun n ↦ ∫ p,g p ∂crossoverRankOneHaarLatticePalmMeasure (d n) (q n) (a n))
      atTop (𝓝 (∫ p,g p ∂crossoverRankOnePalmProfileLaw T)) := by
  intro T d q
  obtain ⟨_,_,_,hLimit⟩ := exists_tendsto_crossoverRankOnePinnedLatticePalmProfile hδ hδ₁ hτ
    a a₀ ha hA hBulk l k hl hk hLen hAspect
  refine (hLimit g hg hM hBd).congr' ?_
  obtain ⟨ε,hε,N,hN⟩ := exists_crossoverPinnedPhysicalRankOneDefectDensity_ne_top hδ hδ₁
  filter_upwards [hk.eventually_ge_atTop N] with n hn
  let F := crossoverRankOnePinnedLatticeWindingIntegral (l n) (k n) (a n)
  let μ := crossoverRankOneHaarLatticeProfileMeasure (d n) (q n) (a n)
  let A := ((2*Real.pi)⁻¹)^(l n) *
    (crossoverRankOneSchurConstraintConstant (k n) (l n) (a n)).toReal *
    crossoverRankOnePhysicalNormalization (l n) (k n) (a n)
  let K := crossoverRankOneLatticeMassFromProfile (l n+1)
  have hK : Measurable K := measurable_crossoverRankOneLatticeMassFromProfile (by omega)
  have hTop (j : ℤ) (D : Finset (Fin (l n+1))) :
      (∫⁻ z,crossoverPinnedPhysicalRankOneDefectDensity j ε D (k n) (a n) z)≠⊤ :=
    hN _ hn (hLen n) _ (hBulk n) ε ⟨hε,le_rfl⟩ D j
  have hC := (crossoverRankOnePhysicalNormalization_pos hδ hδ₁ (l n) (k n) (a n) (hBulk n)).ne'
  have hB (f : P → ℂ) (hf : Measurable f) {c : ℝ} (hc : 0≤c) (hfc : ∀ p, ‖f p‖≤c) :
      (∫ p,f p ∂μ)=(A:ℂ)*F f := by
    change (∫ p,f p ∂crossoverRankOneHaarLatticeProfileMeasure (d n) (q n) (a n))=_
    rw [integral_crossoverRankOneHaarLatticeProfileMeasure _ _ _ hf
      (ae_crossoverRankOneHaarProfileWeight_lt_top (d n) (q n) (a n))]
    simpa only [A,F,K,Complex.ofReal_mul,Complex.ofReal_pow,
      crossoverRankOnePinnedLatticeWindingIntegral,Function.comp_def] using
      crossoverRankOneHaarProfileIntegral_eq_pinned (hLen n) (d n) (q n) (a n) 0
        (hf.comp hK) hc (fun _ ↦ hfc _) hTop hC
  have hU : (((μ univ).toReal:ℝ):ℂ)=(A:ℂ)*F (fun _ ↦ 1) := by
    have h := hB (fun _ ↦ 1) measurable_const zero_le_one (fun _ ↦ by simp)
    simpa only [integral_const,measureReal_def,Complex.real_smul,mul_one] using h
  have hPref : (A:ℂ)≠0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro h
    have hZ := schurFlagReferenceVolumeFactor_mul_crossoverRankOneNormalization hδ hδ₁
      (l n) (k n) (a n) (hBulk n)
    change _*A=_ at hZ
    rw [h,mul_zero] at hZ
    exact (div_pos (by positivity) Real.pi_pos).ne' hZ.symm
  change F g/F (fun _ ↦ 1)=∫ p,g p ∂(μ univ)⁻¹ • μ
  rw [integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,Complex.ofReal_inv,
    hU,hB g hg.measurable hM hBd]
  rw [mul_comm (((A:ℂ)*F (fun _ ↦ 1))⁻¹),← div_eq_mul_inv]
  exact (mul_div_mul_left _ _ hPref).symm

end NHBandPoisson
