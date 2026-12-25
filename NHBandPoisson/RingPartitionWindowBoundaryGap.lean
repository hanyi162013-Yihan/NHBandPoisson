module

public import NHBandPoisson.PoissonPartitionWindowMass
public import NHBandPoisson.RingDiskCountPoissonRate
public import NHBandPoisson.SingleCutWindowBoundaryRate

/-! Planar area controls the expected spectrum near boundaries for
the ring and its coupled partition into ordinary paths. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal BigOperators

namespace NHBandPoisson.OpenPathPartition

set_option maxHeartbeats 1250000 in
theorem integral_unfoldedRing_and_leaf_windowCount_le_of_density {W L : ℕ}
    (P : OpenPathPartition L) (hP : P.minimumLength 1) (hW : 0<W) (hL : 0<L)
    {c C η R : ℝ} (hc : 0<c) (hC : 0≤C) (z : ℂ) (hν : c≤bulkMeanDensityLimit W z)
    {B : Set ℂ} (hB : MeasurableSet B) (hBR : B⊆closedBall (0:ℂ) R)
    (hRing : ∀ u∈B,|unfoldedRingDensity W L z u-1|≤η) :
    let s := Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)
    (∀ l : P.Leaf,∀ u∈B,(finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal≤C) →
    let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
    let Y := P.unfoldedRingLeafEigenvalues (W:=W) s z
    (∫ A,(∑ j,B.indicator (fun _ : ℂ ↦ (1:ℝ)) (X A j))+
      (∑ j,B.indicator (fun _ : ℂ ↦ (1:ℝ)) (Y A j)) ∂matrixLaw W L)≤
      (1+η+C/c)*volume.real B := by
  intro s hDen X Y
  let μ := matrixLaw W L
  let N : ℝ := ((W*L:ℕ):ℝ)
  let V := volume.real B
  let Hx (A : BandMatrix W L) := ∑ j,B.indicator (fun _ : ℂ ↦ (1:ℝ)) (X A j)
  let Hy (A : BandMatrix W L) := ∑ j,B.indicator (fun _ : ℂ ↦ (1:ℝ)) (Y A j)
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hν₀ := hc.trans_le hν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN hν₀)
  have hsN : c*N≤s^2 := by
    have he : s^2=N*bulkMeanDensityLimit W z := Real.sq_sqrt (mul_nonneg hN.le hν₀.le)
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν hN.le
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hY : Measurable Y := P.measurable_unfoldedRingLeafEigenvalues s z
  have hXI : Integrable Hx μ := integrable_configurationWindowCount μ hX hB
  have hYI : Integrable Hy μ := integrable_configurationWindowCount μ hY hB
  have hMassX : (∫ A,Hx A ∂μ)≤(1+η)*V := by
    have hx := abs_integral_unfoldedRingWindowCount_sub_area_le hW hL z hν₀ hB hBR hRing
    have he (A : BandMatrix W L) : (scaledBandWindowCount s z B A:ℝ)=Hx A :=
      scaledBandWindowCount_cast_eq_sum s z B A
    change |(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ)-V|≤η*V at hx
    simp only [he] at hx
    calc
      _≤V+η*V := by linarith only [(le_abs_self _).trans hx]
      _=_ := by ring
  have hMassY : (∫ A,Hy A ∂μ)≤(C/c)*V := by
    have he := P.integral_unfoldedRingLeafWindowCount_le_density hP hW hs hC z hB hBR hDen
    have hFactor : N/s^2≤1/c := by
      calc
        _≤N/(c*N) := div_le_div_of_nonneg_left hN.le (mul_pos hc hN) hsN
        _=_ := by field_simp [hc.ne',hN.ne']
    have hV : 0≤V := measureReal_nonneg
    calc
      _≤(N/s^2)*(C*V) := he
      _≤(1/c)*(C*V) := mul_le_mul_of_nonneg_right hFactor (mul_nonneg hC hV)
      _=_ := by ring
  change (∫ A,Hx A+Hy A ∂μ)≤_
  rw [integral_add hXI hYI]
  exact (add_le_add hMassX hMassY).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem ringLeafWindowCountGap_le_boundaryLayer {W L : ℕ}
    (P : OpenPathPartition L) (s : ℝ) (z : ℂ) {S T : Set ℂ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hSFin : volume S≠∞)
    {r m Δ : ℝ} (hr : 0<r) (hConst : ∀ w∉T,∀ u∈ball w r,u∈S ↔ w∈S) :
    let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
    let Y := P.unfoldedRingLeafEigenvalues (W:=W) s z
    (∫ A,(∑ j,T.indicator (fun _ : ℂ ↦ (1:ℝ)) (X A j))+
      (∑ j,T.indicator (fun _ : ℂ ↦ (1:ℝ)) (Y A j)) ∂matrixLaw W L)≤m*volume.real T →
    (∀ w∈S,(∫ A,|configurationDiskCount (X A) w r-configurationDiskCount (Y A) w r|
      ∂matrixLaw W L)≤Δ) →
    P.ringLeafWindowCountGap W s z S≤m*volume.real T+(Real.pi*r^2)⁻¹*(volume.real S*Δ) := by
  intro X Y hMass hDisk
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hY : Measurable Y := P.measurable_unfoldedRingLeafEigenvalues s z
  have h := integral_abs_setCount_sub_le_of_diskComparison (matrixLaw W L) hX hY
    hS hT hSFin hr hConst hDisk
  have hx (A : BandMatrix W L) :
      (∑ j,S.indicator (fun _ : ℂ ↦ (1:ℝ)) (X A j))=(scaledBandWindowCount s z S A:ℝ) :=
    (scaledBandWindowCount_cast_eq_sum s z S A).symm
  have hy (A : BandMatrix W L) :
      (∑ j,S.indicator (fun _ : ℂ ↦ (1:ℝ)) (Y A j))=
        (P.unfoldedRingLeafWindowCountVector s z (fun _ : Unit ↦ S) A ():ℝ) :=
    (P.unfoldedRingLeafWindowCountVector_cast_eq_sum s z (fun _ : Unit ↦ S) A ()).symm
  simp only [hx,hy] at h
  exact h.trans (add_le_add hMass le_rfl)

end NHBandPoisson.OpenPathPartition
