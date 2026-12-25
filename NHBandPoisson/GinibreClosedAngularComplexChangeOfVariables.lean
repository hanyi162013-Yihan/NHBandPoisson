module

public import NHBandPoisson.GinibreClosedAngularChangeOfVariables
public import NHBandPoisson.GinibreComplexAngularMultiplier
public import NHBandPoisson.GinibreNormalizedBridge

/-! The closed angular change of variables applies to complex weights
by integrating the two parts of each real component. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 3500000 in
theorem exists_ginibreClosedAngularComplexChangeOfVariables (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
      let J := ginibreCyclicHaarJacobian (k:=k) prev β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) δ
      ∀ s : Set (Fin (l+1) × (Fin k × Fin k) → ℝ), MeasurableSet s → s⊆S →
      (∀ x∈s, 0≤J x) →
      ∀ F G : (Fin (l+1) → G[k]) → ℂ, Continuous F → Continuous G →
      F.support⊆E '' s → G.support⊆E '' (T '' s) →
      (∀ x∈s, F (E x)=(J x:ℂ)*G (E (T x))) →
      (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
      ∫ x : Fin l → G[k], G (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k]) := by
  obtain ⟨δ,hδ,hCov⟩ := exists_ginibreClosedAngularChangeOfVariables k hk hq₀ hq₁
  refine ⟨δ,hδ,?_⟩
  intro l q hq prev β₀ β₁ T J E S s hs hSub hJ F G hF hG hSF hSG hRel
  let μ := Measure.pi (fun _ : Fin l ↦ H[k])
  let Ω := Fin (l+1) → G[k]
  let c := @ginibreClosedIncrements (G[k]) _ l
  have hc := measurable_ginibreClosedIncrements (G:=G[k]) l
  have hBound {D : Type} [NormedAddCommGroup D] (f : Ω → D) (hf : Continuous f) :
      ∃ M : ℝ, ∀ z, ‖f z‖≤M := by
    obtain ⟨M,hM⟩ := (isCompact_univ : IsCompact (univ:Set Ω)).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M,fun z ↦ hM z trivial⟩
  have hIntegrable {D : Type} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
      (f : Ω → D) (hf : Continuous f) : Integrable (f ∘ c) μ := by
    obtain ⟨M,hM⟩ := hBound f hf
    refine (integrable_const M).mono' (hf.measurable.comp hc).aestronglyMeasurable ?_
    exact ae_of_all _ (fun z ↦ hM (c z))
  have hReal (f g : Ω → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hSf : f.support⊆E '' s) (hSg : g.support⊆E '' (T '' s))
      (hR : ∀ x∈s, f (E x)=J x*g (E (T x))) :
      (∫ x, f (c x) ∂μ) = ∫ x, g (c x) ∂μ := by
    obtain ⟨a,ha⟩ := hBound f hf
    obtain ⟨b,hb⟩ := hBound g hg
    have hL (a₀ : ℝ) :
        (∫⁻ x, ENNReal.ofReal (a₀*f (c x)) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (a₀*g (c x)) ∂μ := by
      let f' (z : Ω) := ENNReal.ofReal (a₀*f z)
      let g' (z : Ω) := ENNReal.ofReal (a₀*g z)
      have hf' : Continuous f' := ENNReal.continuous_ofReal.comp (continuous_const.mul hf)
      have hg' : Continuous g' := ENNReal.continuous_ofReal.comp (continuous_const.mul hg)
      have hSf' : f'.support⊆E '' s := fun z hz ↦ hSf (fun h ↦ hz (by simp [f',h]))
      have hSg' : g'.support⊆E '' (T '' s) := fun z hz ↦ hSg (fun h ↦ hz (by simp [g',h]))
      have hDom : ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ z, f' z≤C ∧ g' z≤C := by
        refine ⟨ENNReal.ofReal (|a₀| *max a b),ENNReal.ofReal_ne_top,fun z ↦ ?_⟩
        constructor
        · apply ENNReal.ofReal_le_ofReal
          calc
            a₀*f z ≤ |a₀*f z| := le_abs_self _
            _ = |a₀| *|f z| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left
              ((by simpa only [Real.norm_eq_abs] using ha z : |f z|≤a).trans (le_max_left a b)) (abs_nonneg _)
        · apply ENNReal.ofReal_le_ofReal
          calc
            a₀*g z ≤ |a₀*g z| := le_abs_self _
            _ = |a₀| *|g z| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left
              ((by simpa only [Real.norm_eq_abs] using hb z : |g z|≤b).trans (le_max_right a b)) (abs_nonneg _)
      apply hCov l q hq s hs hSub f' g' hf' hg' hDom hSf' hSg'
      intro x hx
      unfold f' g'
      rw [hR x hx,show a₀*(J x*g (E (T x)))=J x*(a₀*g (E (T x))) by ring,
        ENNReal.ofReal_mul (hJ x hx)]
    have hfI : Integrable (fun x ↦ f (c x)) μ := hIntegrable f hf
    have hgI : Integrable (fun x ↦ g (c x)) μ := hIntegrable g hg
    have hp := hL 1
    have hn := hL (-1)
    simp only [one_mul] at hp
    simp only [neg_one_mul] at hn
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfI,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgI,hp,hn]
  have hL (A : ℂ →L[ℝ] ℝ) :
      (∫ x, A (F (c x)) ∂μ)=(∫ x, A (G (c x)) ∂μ) := by
    refine hReal (A ∘ F) (A ∘ G) (A.continuous.comp hF) (A.continuous.comp hG)
      (fun z hz ↦ hSF (fun h ↦ hz (by simp [Function.comp_apply,h])))
      (fun z hz ↦ hSG (fun h ↦ hz (by simp [Function.comp_apply,h]))) ?_
    intro x hx
    change A (F (E x))=J x*A (G (E (T x)))
    rw [hRel x hx]
    change A (J x • G (E (T x)))=_
    exact A.map_smul _ _
  have hFI : Integrable (fun x ↦ F (c x)) μ := hIntegrable F hF
  have hGI : Integrable (fun x ↦ G (c x)) μ := hIntegrable G hG
  change (∫ x, F (c x) ∂μ)=∫ x, G (c x) ∂μ
  apply Complex.ext
  · have h₁ : (∫ x, (F (c x)).re ∂μ)=(∫ x, F (c x) ∂μ).re := integral_re hFI
    have h₂ : (∫ x, (G (c x)).re ∂μ)=(∫ x, G (c x) ∂μ).re := integral_re hGI
    rw [← h₁,← h₂]
    exact hL Complex.reCLM
  · have h₁ : (∫ x, (F (c x)).im ∂μ)=(∫ x, F (c x) ∂μ).im := integral_im hFI
    have h₂ : (∫ x, (G (c x)).im ∂μ)=(∫ x, G (c x) ∂μ).im := integral_im hGI
    rw [← h₁,← h₂]
    exact hL Complex.imCLM

end NHBandPoisson
