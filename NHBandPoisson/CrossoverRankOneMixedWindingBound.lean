module

public import NHBandPoisson.CrossoverRankOnePinnedMixedSignedTest
public import NHBandPoisson.CrossoverRankOnePinnedWindingError
public import NHBandPoisson.CrossoverPinnedRankOneMixedNormalizedDefect

/-! Additivity over the winding charts bounds the two-source signed
integral by the regular contribution and the damaged-sector masses. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l→ℝ×ℝ

theorem integrable_and_norm_integral_crossoverPinnedRankOneMixedPrincipal_sub_regular_le
    (hl : 3≤l+1) (m : ℤ) (k : ℕ) (a z : ℂ) {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (hRad : ∀ p x : ℝ, |p|+|x|≤2*ε → crossoverRankOneRadialMoment k 0 (k+1:ℝ)
      ((‖z‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor p x)≠0) :
    let Q (v : V) := (crossoverPinnedPhysicalRadialChart m v).siteComplement
    let Y (D : Finset J) := ∫⁻ v,crossoverPinnedRankOneMixedDefectDensity ε D k a z m Q v
    (∀ D,Y D≠⊤) →
    let F := crossoverPinnedRankOneMixedSignedTest (l:=l) m k a z
    Integrable ((crossoverPinnedRankOnePrincipalChart m).indicator F) volume ∧
      ‖(∫ v : V,(crossoverPinnedRankOnePrincipalChart m).indicator F v)-
        (∫ v : V,(crossoverPinnedRankOneRegularChart m ρ).indicator F v)‖ ≤
        ∑ D ∈ (Finset.univ : Finset J).powerset.erase ∅,(Y D).toReal := by
  intro Q Y hTop F
  apply integrable_and_norm_integral_pinned_sub_regular_le_of_sectors m hρ hπ F (fun D ↦ (Y D).toReal)
  intro S hS hSub D d
  let B := S∩{v | d v=D}
  let G := B.indicator F
  let K := crossoverPinnedRankOneMixedDefectDensity ε D k a z m Q
  have hB : MeasurableSet B := hS.inter (measurableSet_crossoverPinnedRankOneDefectIndices_eq m ε D)
  have hG : Measurable G := (measurable_crossoverPinnedRankOneMixedSignedTest hl m k a z).indicator hB
  have hPoint (v : V) : ENNReal.ofReal ‖G v‖≤K v := by
    by_cases hv : v∈B
    · have h := mem_crossoverPinnedRankOneDefectSet_of_indices m ε (hSub hv.1)
      have hD : d v=D := hv.2
      change v∈crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε (d v) at h
      rw [hD] at h
      unfold G
      rw [indicator_of_mem hv]
      exact ofReal_norm_crossoverPinnedRankOneMixedSignedTest_le_defectDensity m k a z D hRad h
    · unfold G
      simp only [indicator_of_notMem hv,norm_zero,ENNReal.ofReal_zero,zero_le]
  have hBd : (∫⁻ v,ENNReal.ofReal ‖G v‖)≤Y D := lintegral_mono hPoint
  have hFin : Integrable G volume := ⟨hG.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt hBd (lt_top_iff_ne_top.mpr (hTop D))⟩
  refine ⟨hFin,(norm_integral_le_integral_norm _).trans ?_⟩
  have h := ENNReal.toReal_mono (hTop D) hBd
  rw [← ofReal_integral_eq_lintegral_ofReal hFin.norm (ae_of_all _ fun _ ↦ norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h
  exact h

end NHBandPoisson
