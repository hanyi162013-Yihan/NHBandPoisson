module

public import NHBandPoisson.PoissonDirectionRingIncrementExit
public import NHBandPoisson.PoissonDirectionRingMax
public import NHBandPoisson.RevisedRingLineExit

/-! Both conclusions in (C.1) on a ring. The deleted-row line and the
resolvent column obey the same estimates on a single event. The source
is arbitrary and no distance penalty is needed near it. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


open DirectionRing
open scoped Topology

/-- All block masses are positive, every log increment is small, and
each physical vertex has a uniform energy gap. -/
def ringColumnRegular (δ t : ℝ) (z : ℂ) (v : BandVector W n) : Prop :=
  ∀ b, 0 < blockMass v b ∧
    |Real.log (blockMass v (finRotate n b)) - Real.log (blockMass v b)| ≤ t ∧
    δ/2 ≤ 1-periodicColumnEnergy z v b

theorem ringColumnRegular_of_no_exit {k : ℕ} {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (ht : t ≤ δ/2) {z : ℂ} (hz : z ∈ bulk δ)
    {v : BandVector W (k+1)} (i : Site W (k+1)) (hi : v i ≠ 0)
    (h : (z,v) ∉ (incrementExit t).vector) :
    ringColumnRegular δ t z v := by
  have hv := positive_of_no_exit h i hi
  have hy : pinnedIncrementEquiv k (logMassProfile v) ∈ incrementCube (k+1) t :=
    not_not.mp (mt ((increment_compatible t) z v hv).mp h)
  intro j
  have hInc := hy j
  rw [pinnedIncrementEquiv_val,pinnedRealProfile,← logMassIncrements_eq_pinnedProfile,
    logMassIncrements] at hInc
  refine ⟨hv j,hInc,?_⟩
  unfold periodicColumnEnergy
  rw [← tilt_mass _ v hv]
  exact RevisedRing.margin_of_increment_cube hδ hδ' hz ht hy j

/-- Periodic version of Appendix C.1. This includes all rings from
four blocks through W². The exceptional probability is for the union
over all bonds, all vertices and both ways of representing the line. -/
theorem direction_ring_C1 {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (A : ℕ) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 4 ≤ n → n ≤ W^2 → ∀ z ∈ bulk δ, ∀ i : Site W n,
      matrixLaw W n {X | ¬(ringColumnRegular δ (C*columnEta W) z (pinnedRowCandidate X z i) ∧
        ringColumnRegular δ (C*columnEta W) z (revisedCoreColumn X z i))} ≤
          ENNReal.ofReal (1/(W:ℝ)^A) := by
  obtain ⟨C,hC,h⟩ := increment_risk hδ hδ' A
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun W ↦ C*columnEta W) atTop (𝓝 0) := by
    simpa only [mul_zero] using RevisedRing.tendsto_columnEta.const_mul C
  filter_upwards [h,ht.eventually (ge_mem_nhds (half_pos hδ)),eventually_ge_atTop 1]
    with W hW hη hw n hn hn' z hz i
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  refine (measure_mono_ae ?_).trans (hW _ hn hn' z hz i)
  filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero hw z i,
    ae_ring_shiftedBandMatrix_det_ne_zero hw z] with X hB hA hbad
  by_contra hgood
  change (z,pinnedRowCandidate X z i) ∉ (incrementExit (C*columnEta W)).vector at hgood
  have hpin : pinnedRowCandidate X z i i ≠ 0 := by rw [pinnedRowCandidate_at_pin]; exact one_ne_zero
  have he : pinnedRowCandidate X z i = pinnedRowResidual X z i • revisedCoreColumn X z i :=
    pinnedRowCandidate_eq_residual_smul_resolventColumn X z i hB hA
  refine hbad ⟨ringColumnRegular_of_no_exit hδ hδ' hη hz i hpin hgood,?_⟩
  rw [he,Pi.smul_apply,smul_eq_mul] at hpin
  obtain ⟨hr,hi⟩ := mul_ne_zero_iff.mp hpin
  rw [he,increment_smul _ _ _ hr] at hgood
  exact ringColumnRegular_of_no_exit hδ hδ' hη hz i hi hgood


end NHBandPoisson

