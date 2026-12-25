module

public import NHBandPoisson.PoissonUnitSwitchBlockCoupling
public import NHBandPoisson.PoissonUnitSwitchSquareTail

/-! Clipped localized counts agree with the true unit counts away
from either a missed disk or the upper count tail. The squared
error is uniformly controlled by those two events. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw)

def clippedFiniteRestrictedUnitSwitchCount (a R : ℝ) (K : ℕ) (q : FinitePlanarPoisson.State) : ℝ :=
  (min K (finiteRestrictedUnitSwitchCount a R q):ℝ)

theorem measurable_clippedFiniteRestrictedUnitSwitchCount (a R : ℝ) (K : ℕ) :
    Measurable (clippedFiniteRestrictedUnitSwitchCount a R K) :=
  (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (min K n:ℝ))).comp
    (measurable_finiteRestrictedUnitSwitchCount a R)

set_option maxHeartbeats 4000000 in
theorem exists_poissonClippedSwitchDependentBlocksCoupling :
    ∃ C > (0:ℝ), ∀ {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
      (a : ∀ i, J i → ℝ) {R : ℝ} (_hR : 0 ≤ R)
      (_hSep : ∀ i j, i ≠ j → ∀ (k : J i) (l : J j), 2*(R+2) ≤ dist (a i k) (a j l)) (K : ℕ),
      let D i := poissonUnitBlockDisk (a i) R
      let ν := Measure.pi (fun i ↦ stateLaw (volume.restrict (D i)))
      ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
        P.map Prod.fst = law ∧ P.map Prod.snd = ν ∧
        ∀ i k, (∫ p, ((poissonUnitSwitchCount (a i k) p.1:ℝ) -
            clippedFiniteRestrictedUnitSwitchCount (a i k) R K (p.2 i))^2 ∂P) ≤
          C*Real.exp (-(K:ℝ)/64)+(K:ℝ)^2*Real.exp (-(Real.pi*R^2)) := by
  obtain ⟨C,hC,hCTail⟩ := exists_integral_poissonUnitSwitchSquareTail_le
  refine ⟨C,hC,?_⟩
  intro I _ J _ a R hR hSep K D ν
  obtain ⟨P,hP,hQ,hGood⟩ := exists_poissonUnitSwitchDependentBlocksCoupling (J:=J) a hR hSep
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hP⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hP ▸ inferInstance)
  refine ⟨P,hP,hQ,?_⟩
  intro i k
  let s := a i k
  let X (p : State × (I → FinitePlanarPoisson.State)) : ℝ := poissonUnitSwitchCount s p.1
  let Y (p : State × (I → FinitePlanarPoisson.State)) := clippedFiniteRestrictedUnitSwitchCount s R K (p.2 i)
  let E : Set State := {p | borelWindowCount (ball (s:ℂ) R) p = 0}
  let V := E.indicator (fun _ ↦ (K:ℝ)^2)
  have hE : MeasurableSet E := (measurableSet_singleton 0).preimage
    (measurable_borelWindowCount (B:=ball (s:ℂ) R) measurableSet_ball)
  have hV : Measurable V := measurable_const.indicator hE
  have hY : Measurable Y :=
    (measurable_clippedFiniteRestrictedUnitSwitchCount s R K).comp ((measurable_pi_apply i).comp measurable_snd)
  have hYBound (p) : Y p ≤ (K:ℝ) := by
    change (min K (finiteRestrictedUnitSwitchCount s R (p.2 i)):ℝ) ≤ (K:ℝ)
    exact_mod_cast min_le_left _ _
  have hYNonneg (p) : 0 ≤ Y p := by
    unfold Y clippedFiniteRestrictedUnitSwitchCount
    positivity
  have hX₂ : MemLp X 2 P := (memLp_real_poissonUnitSwitchCount s).comp_measurePreserving π
  have hY₂ : MemLp Y 2 P :=
    (memLp_const (K:ℝ)).mono' hY.aestronglyMeasurable (ae_of_all _ (fun p ↦ by
      rw [Real.norm_of_nonneg (hYNonneg p)]
      exact hYBound p))
  have hD := hX₂.sub hY₂
  have hSq : Integrable (fun p ↦ (X p-Y p)^2) P :=
    (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
  have hTail := π.integrable_comp_of_integrable (integrable_poissonUnitSwitchSquareTail s K)
  have hVoid := π.integrable_comp_of_integrable ((integrable_const ((K:ℝ)^2)).indicator hE)
  have hCompare : ∀ᵐ p ∂P, (X p-Y p)^2 ≤
      poissonUnitSwitchSquareTail s K p.1+V p.1 := by
    filter_upwards [hGood] with p hp
    have hXpos : 0 ≤ X p := by unfold X; positivity
    have hVpos : 0 ≤ V p.1 := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    by_cases hN : K < poissonUnitSwitchCount s p.1
    · rw [poissonUnitSwitchSquareTail,indicator_of_mem (show p.1 ∈ {p | K < poissonUnitSwitchCount s p} from hN)]
      have hKX : (K:ℝ) ≤ X p := by
        change (K:ℝ) ≤ (poissonUnitSwitchCount s p.1:ℝ)
        exact_mod_cast hN.le
      have hYX := (hYBound p).trans hKX
      have hL := pow_le_pow_left₀ (sub_nonneg.mpr hYX) (sub_le_self _ (hYNonneg p)) 2
      exact hL.trans (le_add_of_nonneg_right hVpos)
    · rw [poissonUnitSwitchSquareTail,indicator_of_notMem (show p.1 ∉ {p | K < poissonUnitSwitchCount s p} from hN),zero_add]
      have hN' : poissonUnitSwitchCount s p.1 ≤ K := le_of_not_gt hN
      by_cases hHit : 0 < borelWindowCount (ball (s:ℂ) R) p.1
      · have hSame := hp i k hHit
        have hXY : X p = Y p := by
          unfold X Y clippedFiniteRestrictedUnitSwitchCount
          rw [← hSame]
          exact (min_eq_right (show (poissonUnitSwitchCount s p.1:ℝ) ≤ (K:ℝ) by exact_mod_cast hN')).symm
        rw [hXY,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact hVpos
      · have hZero : p.1 ∈ E := Nat.eq_zero_of_not_pos hHit
        rw [show V p.1 = (K:ℝ)^2 from indicator_of_mem hZero _]
        have hKX : X p ≤ (K:ℝ) := by
          change (poissonUnitSwitchCount s p.1:ℝ) ≤ (K:ℝ)
          exact_mod_cast hN'
        have hAbs : |X p-Y p| ≤ (K:ℝ) :=
          abs_le.mpr ⟨by linarith [hYBound p],by linarith [hYNonneg p]⟩
        rw [← sq_abs (X p-Y p)]
        exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  change (∫ p, (X p-Y p)^2 ∂P) ≤ _
  calc
    _ ≤ ∫ p, poissonUnitSwitchSquareTail s K p.1+V p.1 ∂P := integral_mono_ae hSq (hTail.add hVoid) hCompare
    _ = (∫ p, poissonUnitSwitchSquareTail s K p.1 ∂P)+(∫ p, V p.1 ∂P) := integral_add hTail hVoid
    _ = (∫ p, poissonUnitSwitchSquareTail s K p ∂law)+(K:ℝ)^2*Real.exp (-(Real.pi*R^2)) := by
      have h₁ := integral_map (μ:=P) measurable_fst.aemeasurable
        (measurable_poissonUnitSwitchSquareTail s K).aestronglyMeasurable
      have h₂ := integral_map (μ:=P) measurable_fst.aemeasurable hV.aestronglyMeasurable
      rw [hP] at h₁ h₂
      rw [← h₁,← h₂]
      unfold V
      rw [integral_indicator hE,setIntegral_const,smul_eq_mul]
      change _ + law.real {p | borelWindowCount (ball (s:ℂ) R) p = 0}*(K:ℝ)^2 = _
      rw [real_borelWindowCount_ball_zero _ hR,mul_comm (Real.exp _)]
    _ ≤ _ := by gcongr; exact hCTail s K

theorem exists_poissonClippedSwitchBlocksCoupling :
    ∃ C > (0:ℝ), ∀ {I J : Type} [Fintype I] [Fintype J]
      (a : I → J → ℝ) {R : ℝ} (_hR : 0 ≤ R)
      (_hSep : ∀ i j, i ≠ j → ∀ k l, 2*(R+2) ≤ dist (a i k) (a j l)) (K : ℕ),
      let D i := poissonUnitBlockDisk (a i) R
      let ν := Measure.pi (fun i ↦ stateLaw (volume.restrict (D i)))
      ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
        P.map Prod.fst = law ∧ P.map Prod.snd = ν ∧
        ∀ i k, (∫ p, ((poissonUnitSwitchCount (a i k) p.1:ℝ) -
            clippedFiniteRestrictedUnitSwitchCount (a i k) R K (p.2 i))^2 ∂P) ≤
          C*Real.exp (-(K:ℝ)/64)+(K:ℝ)^2*Real.exp (-(Real.pi*R^2)) := by
  obtain ⟨C,hC,h⟩ := exists_poissonClippedSwitchDependentBlocksCoupling
  refine ⟨C,hC,?_⟩
  intro I J _ _ a R hR hSep K
  exact h (J:=fun _ ↦ J) a hR hSep K

end NHBandPoisson.PlanarPoissonSample
