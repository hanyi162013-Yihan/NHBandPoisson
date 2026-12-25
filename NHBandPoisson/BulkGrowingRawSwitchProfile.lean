module

public import NHBandPoisson.BulkGrowingSwitchPathCoupling
public import NHBandPoisson.PoissonUnitSwitchMax
public import NHBandPoisson.UnitMeshMonotoneApproximation

/-! The actual centered cumulative counts of both matrix views are
uniformly close to the common Poisson interpolant on the coupling. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointRawCenteredSwitchProfile {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (t : unitInterval) : ℝ :=
  (((bandSegmentTieTimes s z ((t:ℝ)*(r:ℝ)) (cutPairView A v)).ncard:ℝ)-
    (4/Real.pi)*((t:ℝ)*(r:ℝ)))/Real.sqrt (r:ℝ)

theorem measurable_bandJointRawCenteredSwitchProfile_eval {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (v : Bool) (t : unitInterval) :
    Measurable (fun A : BandMatrix W L ↦ bandJointRawCenteredSwitchProfile s z r A v t) := by
  have hX (i : Fin (Fintype.card (Site W L))) :
      Measurable (fun A : BandMatrix W L ↦ bandSegmentUnfoldedPoints s z (cutPairView A v) i) :=
    (measurable_pi_apply i).comp ((measurable_unfoldedRingEigenvalues s z).comp (measurable_cutPairView W L v))
  exact (((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_ncard_nearestTieTimes_inter_Ioo hX ((t:ℝ)*(r:ℝ)))).sub_const _).div_const _

set_option maxHeartbeats 10000000 in
theorem exists_bandGrowingRawSwitchProfileApproximationCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
        P.map Prod.fst = law.prod openUnitUniform ∧
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        ∀ᵐ p ∂P,
          (∀ᶠ n in atTop, ∀ v : Bool,
            (bandSegmentTieTimes (s n) (z n) (r n:ℝ) (cutPairView (p.2 n) v)).Finite) ∧
          ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v : Bool) (t : unitInterval),
            |bandJointRawCenteredSwitchProfile (s n) (z n) (r n) (p.2 n) v t-
              poissonInterpolatedCenteredSwitchPath (r n) p.1.1 t| < ε := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hGrid⟩ :=
    exists_bandGrowingSwitchGridCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,?_⟩
  filter_upwards [hGrid,hτ.quasiMeasurePreserving.ae ae_poissonLineSwitchCountReal_sub_eq_unitCount,
    hτ.quasiMeasurePreserving.ae ae_eventually_poissonUnitSwitchCount_div_sqrt_lt] with p hG hUnit hMax
  refine ⟨hG.mono (fun _ hn v ↦ (hn v).1),?_⟩
  intro ε hε
  filter_upwards [hG,hR.eventually (hMax ε hε)] with n hn hM
  intro v t
  let R := r n
  let T (u : ℝ) := bandSegmentTieTimes (s n) (z n) u (cutPairView (p.2 n) v)
  let F (u : ℝ) := ((T u).ncard:ℝ)
  let L₀ := 4/Real.pi
  let u := (t:ℝ)*(R:ℝ)
  have h0 : F 0 = 0 := by simp [F,T,bandSegmentTieTimes]
  have hu : 0 ≤ u := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  have hN : u ≤ R := by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg R)
  have hF : MonotoneOn F (Icc 0 (R:ℝ)) := by
    intro a ha b hb hab
    have hFin : (T b).Finite := (hn v).1.subset
      (inter_subset_inter_right _ (Ioo_subset_Ioo_right hb.2))
    change ((T a).ncard:ℝ) ≤ ((T b).ncard:ℝ)
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ (Ioo_subset_Ioo_right hab)) hFin
  have hEq := bandJointInterpolatedCenteredSwitchPath_eq_of_counts
    (s n) (z n) R (p.2 n) v (τ p) (hn v).2 hUnit
  rw [← hEq,abs_sub_comm]
  change |unitMeshInterpolation R (fun j : ℕ ↦ F ((j+1:ℕ):ℝ)-F (j:ℝ)-L₀) u/Real.sqrt (R:ℝ)-
    (F u-L₀*u)/Real.sqrt (R:ℝ)| < ε
  rcases hN.eq_or_lt with he | hl
  · rw [he,unitMeshInterpolation_centered_right h0 L₀,sub_self,abs_zero]
    exact hε
  · let j := ⌊u⌋₊
    have hj : j < R := by exact_mod_cast (Nat.floor_le hu).trans_lt hl
    have hJ : j+1 ≤ R := Nat.succ_le_of_lt hj
    have hBound := abs_unitMeshInterpolation_sub_centered_le h0 hF L₀ hu hl
    have hStep : F ((j+1:ℕ):ℝ)-F (j:ℝ) = (poissonUnitSwitchCount (j:ℝ) (τ p):ℝ) := by
      change bandSegmentSwitchCountAtNat (s n) (z n) (j+1) (p.2 n) v-
        bandSegmentSwitchCountAtNat (s n) (z n) j (p.2 n) v = _
      rw [(hn v).2 (j+1) hJ,(hn v).2 j ((Nat.le_succ _).trans hJ),hUnit]
    change |unitMeshInterpolation R _ u-(F u-L₀*u)| ≤ F ((j+1:ℕ):ℝ)-F (j:ℝ) at hBound
    rw [hStep] at hBound
    rw [← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right hBound (Real.sqrt_nonneg _)).trans_lt (hM j hj)

end NHBandPoisson
