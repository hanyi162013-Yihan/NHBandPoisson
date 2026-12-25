module

public import NHBandPoisson.PartitionWindowPositionPoissonError
public import NHBandPoisson.PoissonUnfoldedOpenWindowMean

/-! The first intensity of the cut configuration is the size-weighted
average of its ordinary path densities. Uniform density errors
therefore control the total variation of the accompanying Poisson law. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

set_option maxHeartbeats 1100000 in
theorem abs_law_measureReal_sub_le_of_relativeIntensity {σ ρ : Measure ℂ}
    [IsFiniteMeasure σ] [IsFiniteMeasure ρ] {ε : ℝ} (hε : 0≤ε) (hε₁ : ε≤1)
    (hClose : ∀ U : Set ℂ,MeasurableSet U → |σ.real U-ρ.real U|≤ε*ρ.real U)
    {S : Set PlanarVagueMeasure} (hS : MeasurableSet S) :
    |(law σ:Measure PlanarVagueMeasure).real S-(law ρ:Measure PlanarVagueMeasure).real S|≤
      3*ε*ρ.real univ := by
  let κ := ENNReal.ofReal (1-ε) • ρ
  let : IsFiniteMeasure κ := ⟨by
    unfold κ
    rw [Measure.smul_apply,smul_eq_mul]
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ _)).lt_top⟩
  have hκ (U : Set ℂ) : κ.real U=(1-ε)*ρ.real U := by
    unfold κ
    rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁)]
    rfl
  have hκρ : κ≤ρ := by
    apply Measure.le_iff.mpr
    intro U _
    apply (ENNReal.toReal_le_toReal (measure_ne_top κ _) (measure_ne_top ρ _)).mp
    change κ.real U≤ρ.real U
    rw [hκ]
    nlinarith only [mul_nonneg hε (measureReal_nonneg (μ:=ρ) (s:=U))]
  have hκσ : κ≤σ := by
    apply Measure.le_iff.mpr
    intro U hU
    apply (ENNReal.toReal_le_toReal (measure_ne_top κ _) (measure_ne_top σ _)).mp
    change κ.real U≤σ.real U
    rw [hκ]
    linarith only [(abs_le.mp (hClose U hU)).1,show (1-ε)*ρ.real U=ρ.real U-ε*ρ.real U by ring]
  have hσ := abs_law_measureReal_sub_le_of_intensity_le hκσ S hS
  have hρ := abs_law_measureReal_sub_le_of_intensity_le hκρ S hS
  rw [abs_sub_comm] at hρ
  refine (abs_sub_le _ ((law κ:Measure PlanarVagueMeasure).real S) _).trans ?_
  refine (add_le_add hσ hρ).trans ?_
  change σ.real univ-κ.real univ+(ρ.real univ-κ.real univ)≤_
  rw [hκ]
  linarith only [(abs_le.mp (hClose univ MeasurableSet.univ)).2,
    show (1-ε)*ρ.real univ=ρ.real univ-ε*ρ.real univ by ring]

end NHBandPoisson.FinitePlanarPoisson

namespace NHBandPoisson.OpenPathPartition

open FinitePlanarPoisson

set_option maxHeartbeats 1150000 in
theorem unfoldedLeafMeanWindowIntensity_real_apply_eq_density {W L : ℕ}
    (P : OpenPathPartition L) (hP : P.minimumLength 1) (hW : 0<W) (hL : 0<L)
    (z : ℂ) (hν : 0<bulkMeanDensityLimit W z) {B : Set ℂ} (hB : MeasurableSet B)
    {U : Set ℂ} (hU : MeasurableSet U) :
    let N : ℝ := ((W*L:ℕ):ℝ)
    let s := Real.sqrt (N*bulkMeanDensityLimit W z)
    (P.unfoldedLeafMeanWindowIntensity W s z B).real U=
      ∑ l : P.Leaf,((W*P.leafLength l:ℕ):ℝ)/N*
        (∫ u in U∩B,(finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal/bulkMeanDensityLimit W z) := by
  intro N s
  let ν := bulkMeanDensityLimit W z
  let X (l : P.Leaf) (A : BandMatrix W (P.leafLength l)) :=
    fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let τ (l : P.Leaf) := meanWindowIntensity (openMatrixLaw W (P.leafLength l)) (X l) B
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN hν)
  have hs₂ : s^2=N*ν := Real.sq_sqrt (mul_nonneg hN.le hν.le)
  change (∑ l,τ l).real U=_
  rw [measureReal_def,Measure.finsetSum_apply _ _ _,ENNReal.toReal_sum (fun l _ ↦ measure_ne_top (τ l) _)]
  apply Finset.sum_congr rfl
  intro l _
  have hℓ : 0<P.leafLength l := Nat.succ_le_iff.mp (P.leafLength_ge_of_minimumLength hP l)
  change (τ l).real U=_
  rw [meanWindowIntensity_real_apply _ (measurable_unfoldedRingEigenvalues s z) hB hU]
  change (∫ A : BandMatrix W (P.leafLength l),(scaledBandWindowCount s z (U∩B) A:ℝ)
      ∂openMatrixLaw W (P.leafLength l))=_
  rw [integral_scaledOpenWindowCount_eq_density hW hℓ hs z (hU.inter hB),integral_div,hs₂]
  change ((W*P.leafLength l:ℕ):ℝ)/(N*ν)*
      (∫ u in U∩B,(finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal)=
    ((W*P.leafLength l:ℕ):ℝ)/N*
      ((∫ u in U∩B,(finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal)/ν)
  field_simp [hN.ne',hν.ne']

set_option maxHeartbeats 1250000 in
theorem abs_unfoldedLeafMeanWindowIntensity_real_sub_area_le {W L : ℕ}
    (P : OpenPathPartition L) (hP : P.minimumLength 1) (hW : 0<W) (hL : 0<L)
    (z : ℂ) (hν : 0<bulkMeanDensityLimit W z) {B : Set ℂ} (hB : MeasurableSet B)
    {R ε : ℝ} (hBR : B⊆closedBall (0:ℂ) R) :
    let s := Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)
    (∀ l : P.Leaf,∀ u∈B,|(finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal/
      bulkMeanDensityLimit W z-1|≤ε) →
    ∀ U : Set ℂ,MeasurableSet U →
      |(P.unfoldedLeafMeanWindowIntensity W s z B).real U-volume.real (U∩B)|≤
        ε*volume.real (U∩B) := by
  intro s hρ U hU
  let ν := bulkMeanDensityLimit W z
  let N : ℝ := ((W*L:ℕ):ℝ)
  let V := volume.real (U∩B)
  let p (l : P.Leaf) := ((W*P.leafLength l:ℕ):ℝ)/N
  let d (l : P.Leaf) (u : ℂ) := (finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal/ν
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hp₀ (l : P.Leaf) : 0≤p l := by unfold p; positivity
  have hp : (∑ l,p l)=1 := by
    have hMass : (∑ l : P.Leaf,((W*P.leafLength l:ℕ):ℝ))=N := by
      push_cast
      rw [← Finset.mul_sum,← Nat.cast_sum,P.sum_leafLength]
      simp only [N,Nat.cast_mul]
    unfold p
    rw [← Finset.sum_div,hMass,div_self hN.ne']
  have hd (l : P.Leaf) : Continuous (d l) := by
    have hℓ : 0<P.leafLength l := Nat.succ_le_iff.mp (P.leafLength_ge_of_minimumLength hP l)
    exact ((continuous_finiteOpenDensity_toReal hW hℓ).comp
      (continuous_const.add (continuous_id.div_const _))).div_const _
  have hBound (l : P.Leaf) : |(∫ u in U∩B,d l u)-V|≤ε*V :=
    abs_integral_density_sub_area_le (hd l) (hU.inter hB) (inter_subset_right.trans hBR)
      (fun u hu ↦ hρ l u hu.2)
  rw [P.unfoldedLeafMeanWindowIntensity_real_apply_eq_density hP hW hL z hν hB hU]
  change |(∑ l,p l*(∫ u in U∩B,d l u))-V|≤ε*V
  have he : (∑ l,p l*((∫ u in U∩B,d l u)-V))=(∑ l,p l*(∫ u in U∩B,d l u))-V := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]
  rw [← he]
  calc
    _≤∑ l,|p l*((∫ u in U∩B,d l u)-V)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ l,p l*(ε*V) := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul,abs_of_nonneg (hp₀ l)]
      exact mul_le_mul_of_nonneg_left (hBound l) (hp₀ l)
    _=_ := by rw [← Finset.sum_mul,hp,one_mul]

end NHBandPoisson.OpenPathPartition
