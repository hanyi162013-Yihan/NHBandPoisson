module

public import NHBandPoisson.PartitionWindowMomentBounds
public import NHBandPoisson.SingleCutBorelWindowComparison

/-! After cutting into a finite family of paths, the mean counting
measure in unfolded windows is still bounded by planar area. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

namespace OpenPathPartition

variable {W L : ℕ} {I : Type*} [Fintype I]

theorem unfoldedRingLeafWindowCountVector_cast_eq_sum (P : OpenPathPartition L)
    (s : ℝ) (z : ℂ) (B : I→Set ℂ) (A : BandMatrix W L) (i : I) :
    (P.unfoldedRingLeafWindowCountVector s z B A i:ℝ)=
      ∑ j,(B i).indicator (1:ℂ→ℝ) (P.unfoldedRingLeafEigenvalues s z A j) := by
  rw [unfoldedRingLeafWindowCountVector,Nat.cast_sum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro l _
  rw [scaledBandWindowCount_cast_eq_sum]
  rfl

set_option maxHeartbeats 750000 in
theorem integral_unfoldedRingLeafWindowCount_le_density (P : OpenPathPartition L)
    (hP : P.minimumLength 1) (hW : 0<W) {s C : ℝ} (hs : 0<s) (hC : 0≤C) (z : ℂ)
    {R : ℝ} {B : Set ℂ} (hB : MeasurableSet B) (hSub : B⊆closedBall (0:ℂ) R)
    (hDen : ∀ l : P.Leaf,∀ u∈B,(finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal≤C) :
    (∫ A : BandMatrix W L,∑ j,B.indicator (1:ℂ→ℝ) (P.unfoldedRingLeafEigenvalues s z A j)
      ∂matrixLaw W L)≤(((W*L:ℕ):ℝ)/s^2)*(C*volume.real B) := by
  let U : Unit→Set ℂ := fun _ ↦ B
  have he (A : BandMatrix W L) :
      (∑ j,B.indicator (1:ℂ→ℝ) (P.unfoldedRingLeafEigenvalues s z A j))=
        (P.unfoldedRingLeafWindowCountVector s z U A ():ℝ) :=
    (P.unfoldedRingLeafWindowCountVector_cast_eq_sum s z U A ()).symm
  simp_rw [he]
  rw [P.integral_unfoldedRingLeafWindowCountVector_eq_sum W s z (fun _ ↦ hB) ()]
  let V := (volume : Measure ℂ).real B
  have hVol : (volume : Measure ℂ) B≠∞ := ne_top_of_le_ne_top
    (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hSub)
  have hConst : IntegrableOn (fun _ : ℂ ↦ C) B (volume : Measure ℂ) := integrableOn_const hVol
  have hMass : (∑ l : P.Leaf,((W*P.leafLength l:ℕ):ℝ))=((W*L:ℕ):ℝ) := by
    push_cast
    rw [← Finset.mul_sum,← Nat.cast_sum,P.sum_leafLength]
  calc
    _≤∑ l : P.Leaf,(((W*P.leafLength l:ℕ):ℝ)/s^2)*(C*V) := by
      apply Finset.sum_le_sum
      intro l _
      have hℓ : 0<P.leafLength l := Nat.succ_le_iff.mp (P.leafLength_ge_of_minimumLength hP l)
      let d (u : ℂ) := (finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal
      have hd : Continuous d := (continuous_finiteOpenDensity_toReal hW hℓ).comp
        (continuous_const.add (continuous_id.div_const _))
      have hI : IntegrableOn d B (volume : Measure ℂ) :=
        (hd.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set hSub
      have hBound : (∫ u in B,d u)≤C*V := by
        have h := integral_mono_ae hI hConst ((ae_restrict_mem hB).mono (hDen l))
        rw [setIntegral_const,smul_eq_mul] at h
        exact h.trans_eq (mul_comm _ _)
      change (∫ A : BandMatrix W (P.leafLength l),(scaledBandWindowCount s z B A:ℝ)
        ∂openMatrixLaw W (P.leafLength l))≤_
      rw [integral_scaledOpenWindowCount_eq_density hW hℓ hs z hB]
      exact mul_le_mul_of_nonneg_left hBound (by positivity)
    _=_ := by rw [← Finset.sum_mul,← Finset.sum_div,hMass]

end OpenPathPartition

theorem exists_poissonPartition_windowMean_upper
    {δ c C : ℝ} {M : ℕ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C)
    (hOpen : OpenBulkDensityUpper δ C M)
    (W L : ℕ→ℕ) (s : ℕ→ℝ) (P : ∀ n,OpenPathPartition (L n))
    (hs : ∀ n,0<s n) (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤(s n)^2)
    (hStop : Tendsto s atTop atTop)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L)
    (hSizes : ∀ᶠ n in atTop,(P n).minimumLength 1 ∧ ∀ l : (P n).Leaf,M≤(P n).leafLength l)
    {R : ℝ} (hR : 0≤R) :
    ∃ D≥0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ B : Set ℂ,MeasurableSet B→B⊆closedBall (0:ℂ) R →
      (∫ A : BandMatrix (W n) (L n),
        (∑ j,B.indicator (1:ℂ→ℝ) ((s n:ℂ)*(orderedEigenvalues A j-z)))+
        (∑ j,B.indicator (1:ℂ→ℝ) ((P n).unfoldedRingLeafEigenvalues (s n) z A j))
          ∂matrixLaw (W n) (L n))≤D*volume.real B := by
  obtain ⟨C₀,hC₀,hRing⟩ := exists_cutPair_scaledWindowMean_upper hδ hδ' hc
    W L s hs hSN hStop hW hL hN hScale hR
  refine ⟨C₀+C/c,add_nonneg hC₀ (div_nonneg hC hc.le),?_⟩
  filter_upwards [hRing,hSizes,hStop.eventually_ge_atTop (8*R/δ)] with n hn hP hBig z hz B hB hSub
  let X (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z)
  let Y (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues (s n) z A
  let N : ℝ := ((W n*L n:ℕ):ℝ)
  have hNr : 0<N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n))
  have hDen (l : (P n).Leaf) (u : ℂ) (hu : u∈B) :
      (finiteOpenDensity (W n) ((P n).leafLength l) (z+u/(s n:ℂ))).toReal≤C := by
    have hU : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hSub hu
    have hGeo : (‖u‖+0)/s n≤δ/8 := by
      rw [add_zero]
      apply (div_le_iff₀ (hs n)).mpr
      have h := (div_le_iff₀ hδ).mp hBig
      linarith
    have hShift : z+u/(s n:ℂ)∈bulk (δ/2) := by
      apply unfolded_closedBall_subset_bulk hδ hδ'.le (hs n) hz hGeo
      rw [zero_div]
      exact mem_closedBall_self le_rfl
    exact ENNReal.toReal_le_of_le_ofReal hC (hOpen _ _ (Nat.succ_le_iff.mp (hW n)) (hP.2 l) _ hShift)
  have hX : Measurable X := measurable_unfoldedRingEigenvalues (s n) z
  have hY : Measurable Y := (P n).measurable_unfoldedRingLeafEigenvalues _ _
  have hI₁ := integrable_configurationWindowCount (matrixLaw (W n) (L n)) hX hB
  have hI₂ := integrable_configurationWindowCount (matrixLaw (W n) (L n)) hY hB
  change (∫ A,(∑ j,B.indicator (1:ℂ→ℝ) (X A j))+(∑ j,B.indicator (1:ℂ→ℝ) (Y A j))
    ∂matrixLaw (W n) (L n))≤_
  rw [integral_add hI₁ hI₂]
  have hXR (A : BandMatrix (W n) (L n)) :
      (∑ j,B.indicator (1:ℂ→ℝ) (X A j))=(scaledBandWindowCount (s n) z B A:ℝ) :=
    (scaledBandWindowCount_cast_eq_sum (s n) z B A).symm
  simp_rw [hXR]
  have hYBound := (P n).integral_unfoldedRingLeafWindowCount_le_density
    hP.1 (Nat.succ_le_iff.mp (hW n)) (hs n) hC z hB hSub hDen
  have hFactor : N/(s n)^2≤1/c := by
    calc
      _≤N/(c*N) := div_le_div_of_nonneg_left hNr.le (mul_pos hc hNr) (hSN n)
      _=1/c := by field_simp [hc.ne',hNr.ne']
  have hY' : (∫ A,∑ j,B.indicator (1:ℂ→ℝ) (Y A j) ∂matrixLaw (W n) (L n))≤
      (C/c)*volume.real B := by
    exact (hYBound.trans (mul_le_mul_of_nonneg_right hFactor (mul_nonneg hC measureReal_nonneg))).trans_eq (by ring)
  exact (add_le_add (hn z hz B hB hSub).1 hY').trans_eq (by ring)

end NHBandPoisson
