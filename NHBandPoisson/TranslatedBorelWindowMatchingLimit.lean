module

public import NHBandPoisson.TranslatedBorelWindowCountLimit
public import NHBandPoisson.WindowFamilyMatchingSymmDiff
public import NHBandPoisson.GrowingWindowFamilyMatchingLimit
public import NHBandPoisson.BulkBorelWindowObservableLimit

/-! The simultaneous spatial coupling extends to arbitrary fixed Borel
shapes translated inside an admissible growing observation region. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

theorem poissonObservationErrorScale_mono_radius (W N : ℕ) {R S : ℝ}
    (hR : 0≤R) (hRS : R≤S) :
    poissonObservationErrorScale W N R≤poissonObservationErrorScale W N S := by
  unfold poissonObservationErrorScale
  have hA : 0≤1+R := by linarith
  have hAB : 1+R≤1+S := by linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ hA hAB _) (Real.sqrt_le_sqrt hAB)
      (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)

universe u

def BulkTranslatedBorelWindowMatching (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ) (K : ℝ),
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) K) →
        ∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),(∀ n,0<R n) →
          (∀ n i,K+‖a n i‖<R n) →
          Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
          ∀ k : ℕ → ℕ,(∀ n,2*R n<(k n:ℝ)) →
          ∀ r>0,∀ ε>0,∀ᶠ n in atTop,∀ z∈bulk δ,
            let U (i : I) := translatedWindow (a n i) (B i)
            let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
            FullPlanarWindowFamilyPoissonMatching (μ (W n) (L n)) s z U (k n) r ε

theorem bulkTranslatedBorelWindowMatching_of_rate_and_mean
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hRate : BulkGrowingWindowFamilyMatchingSquareRootGrid.{u} μ)
    (hMean : BulkGrowingWindowMeanUpper μ) : BulkTranslatedBorelWindowMatching.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale I _ B K hB hBK a R hR hBounds hGrowth k hk r hr ε hε
  obtain ⟨C,hC,b,hb,hMean⟩ := hMean δ hδ hδ' W L hW hL hN hScale
  let η := ε/(4*(C+1))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨D,hD,hNull,hDK,hErr⟩ := exists_compact_windowFamily_uniform_translatedApproximation hB hBK hη
  let U n i := translatedWindow (a n i) (B i)
  let V n i := translatedWindow (a n i) (D i)
  let E n := ⋃ i,U n i ∆ V n i
  have hU n i := measurableSet_translatedWindow (a n i) (hB i)
  have hV n i := measurableSet_translatedWindow (a n i) (hD i).measurableSet
  have hE n : MeasurableSet (E n) := MeasurableSet.iUnion fun i ↦ (hU n i).symmDiff (hV n i)
  have hUR n i : U n i⊆ball (0:ℂ) (R n) :=
    (translatedWindow_subset_closedBall (hBK i) le_rfl).trans (closedBall_subset_ball (hBounds n i))
  have hVR n i : V n i⊆ball (0:ℂ) (R n) :=
    (translatedWindow_subset_closedBall (hDK i) le_rfl).trans (closedBall_subset_ball (hBounds n i))
  have hER n : E n⊆closedBall (0:ℂ) (R n) := iUnion_subset fun i ↦
    symmDiff_subset_union.trans ((union_subset (hUR n i) (hVR n i)).trans ball_subset_closedBall)
  have hRk n : R n≤(k n:ℝ) := by linarith only [hR n,hk n]
  have hVrect n i := (hVR n i).trans (ball_subset_planarSquare (R n))
  let invSize (n : ℕ) := (((W n*L n:ℕ):ℝ))⁻¹
  have hInv n : 0 < invSize n := inv_pos.mpr (by exact_mod_cast (show 0<W n*L n from by
    exact Nat.mul_pos (by have := hW n; omega) (by have := hL n; omega)))
  have hInv₀ : Tendsto invSize atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hFrontier := tendsto_volumeReal_windowFrontierUnion_translated D (fun i ↦ (hD i).isBounded)
    hNull a hInv hInv₀
  have hMatch := eventually_growingWindowFamilyMatching_of_rate hRate hδ hδ' W L hW hL hN hScale
    R hR k hk V hV hVrect hGrowth hFrontier hr (show 0<ε/2 by positivity)
  have hηMul : (C+1)*η=ε/4 := by
    unfold η
    field_simp
  filter_upwards [hMatch,hMean,(tendsto_order.mp hGrowth).2 b hb] with n hn hM hSmall
  intro z hz U' s
  have hΘ : poissonObservationErrorScale (W n) (W n*L n) (R n+1)≤b :=
    (poissonObservationErrorScale_mono_radius _ _ (by linarith only [hR n])
      (by linarith only [hR n])).trans hSmall.le
  have hMeanErr := hM (R n) (hR n) hΘ z hz (E n) (hE n) (hER n)
  have hIn (i : I) : U n i∆V n i⊆E n := subset_iUnion (fun j ↦ U n j∆V n j) i
  have hArea : C*volume.real (E n)+volume.real (E n) ≤ ε/4 := by
    rw [← add_one_mul,← hηMul]
    exact mul_le_mul_of_nonneg_left (hErr (a n)) (by positivity)
  refine ((hn z hz).of_family_symmDiff (hU n) (hV n)
    (fun i ↦ (hUR n i).trans (ball_subset_ball (hRk n)))
    (fun i ↦ (hVR n i).trans (ball_subset_ball (hRk n)))
    (hE n) (isBounded_closedBall.subset (hER n)) hIn).mono le_rfl ?_
  linarith only [hMeanErr,hArea,hε]

end NHBandPoisson
