module

public import NHBandPoisson.GinibreSpectralBridgeMaximum
public import NHBandPoisson.GinibreSpectralBridgeEnergyMoments
public import NHBandPoisson.GinibreSpectralBridgeGaugedPrefix
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The maximum displacement estimate transfers to the original
increments by bounding the two gauge endpoints by the total energy. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)

theorem ginibreGroupIntervalProduct_prefix {G : Type*} [Group G] {L m : ℕ}
    (x : Fin L → G) (hm : m≤L) :
    ginibreGroupIntervalProduct x 0 m = ginibreOrderedFinProduct (x ∘ Fin.castLE hm) := by
  unfold ginibreGroupIntervalProduct
  rw [dite_eq_left hm]
  congr 1
  funext i
  apply congrArg x
  apply Fin.ext
  simp [ginibreIntervalSite]

theorem ginibreUnitaryChordalLength_prefix_le_maximum {k L m : ℕ}
    (x : Fin L → G[k]) (hm : m≤L) :
    ginibreUnitaryChordalLength (ginibreOrderedFinProduct (x ∘ Fin.castLE hm))≤
      ginibreHeatPrefixMaximum x := by
  rw [← ginibreGroupIntervalProduct_prefix x hm]
  let i : Fin (L+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  exact Finset.le_sup'
    (fun j : Fin (L+1) ↦ ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x 0 j.val))
    (Finset.mem_univ i)

theorem ginibreHeatPrefixMaximum_of_gauge_le {k l : ℕ} (x γ a : Fin (l+1) → G[k])
    {B : ℝ}
    (hGauge : ∀ i, x i=a ((finRotate (l+1)).symm i)*γ i*(a i)⁻¹)
    (hA : ∀ i, ginibreUnitaryChordalLength (a i)≤B) :
    ginibreHeatPrefixMaximum γ≤ginibreHeatPrefixMaximum x+2*B := by
  unfold ginibreHeatPrefixMaximum at ⊢
  apply Finset.sup'_le
  intro j _
  let m := j.val
  have hm : m≤l+1 := Nat.le_of_lt_succ j.isLt
  let e : Fin m → Fin (l+1) := Fin.castLE hm
  let b (t : ℕ) := ginibreCyclicGaugeEndpoint a t
  have he : ginibreOrderedFinProduct (x ∘ e)=b 0*ginibreOrderedFinProduct (γ ∘ e)*(b m)⁻¹ := by
    have hr : (x ∘ e) = fun i : Fin m ↦
        a ((finRotate (l+1)).symm (e i))*γ (e i)*(a (e i))⁻¹ := funext fun i ↦ hGauge (e i)
    rw [hr]
    exact ginibreOrderedFinProduct_prefix_cyclicGauge hm γ a
  have hz := ginibreUnitaryChordalLength_of_gauge_le he
  have hv := ginibreUnitaryChordalLength_prefix_le_maximum x hm
  have hb (t : ℕ) : ginibreUnitaryChordalLength (b t)≤B := hA _
  rw [ginibreGroupIntervalProduct_prefix γ hm]
  change ginibreUnitaryChordalLength (ginibreOrderedFinProduct (γ ∘ e)) ≤ ginibreHeatPrefixMaximum x+2*B
  exact hz.trans ((add_le_add (add_le_add hv (hb 0)) (hb m)).trans_eq (by ring))

set_option maxHeartbeats 5600000 in
theorem exists_eLpNorm_ginibreSpectralHeatBridge_gauged_maximum_le (k : ℕ) (hk : 0<k)
    {B : ℝ} (hB : 0≤B) :
    ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, 2≤j → ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l : ℕ, 1≤l →
      (l+1:ℝ)*τ≤T →
      let Ω := Fin (l+1) → G[k]
      let ν := ginibreSpectralHeatBridge k τ l
      ∀ S : Set Ω, MeasurableSet S → ∀ γ a : Ω → Fin (l+1) → G[k], Measurable γ →
      (∀ x∈S, ∀ i, x i=a x ((finRotate (l+1)).symm i)*γ x i*(a x i)⁻¹) →
      (∀ x∈S, ∀ i, ginibreUnitaryChordalLength (a x i)≤B*Real.sqrt (ginibreTotalStepEnergy x)) →
      eLpNorm (fun x ↦ ginibreHeatPrefixMaximum (γ x)) ((2*j:ℕ):ℝ≥0∞) (ν.restrict S)≤
        ENNReal.ofReal (C*Real.sqrt ((l+1:ℝ)*τ)) := by
  obtain ⟨T₁,hT₁,hMax⟩ := exists_eLpNorm_ginibreSpectralHeatBridge_maximum_le k hk
  obtain ⟨T₂,hT₂,hEnergy⟩ := exists_eLpNorm_ginibreSpectralHeatBridge_total_length_le k hk
  refine ⟨min T₁ T₂,lt_min hT₁ hT₂,fun j hj ↦ ?_⟩
  obtain ⟨A,hA,h₁⟩ := hMax j hj
  obtain ⟨C,hC,h₂⟩ := hEnergy j (by omega)
  refine ⟨A+2*B*C,by positivity,?_⟩
  intro τ hτ l hl hTime Ω ν S hS γ a hγ hGauge hEndpoints
  let p : ℝ≥0∞ := ((2*j:ℕ):ℝ≥0∞)
  let θ := Real.sqrt ((l+1:ℝ)*τ)
  let F := ginibreHeatPrefixMaximum (k:=k) (L:=l+1)
  let E (x : Ω) := Real.sqrt (ginibreTotalStepEnergy x)
  let g (x : Ω) := ginibreHeatPrefixMaximum (γ x)
  have hp : 1≤p := by unfold p; exact_mod_cast (show 1≤2*j by omega)
  have hF : eLpNorm F p (ν.restrict S)≤ENNReal.ofReal (A*θ) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (h₁ τ hτ l (hTime.trans (min_le_left _ _)))
  have hE : eLpNorm E p (ν.restrict S)≤ENNReal.ofReal (C*θ) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (h₂ τ hτ l hl (hTime.trans (min_le_right _ _)))
  have hE' : eLpNorm ((2*B) • E) p (ν.restrict S)≤ENNReal.ofReal (2*B*(C*θ)) := by
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (by positivity : 0≤2*B),
      ENNReal.ofReal_mul (by positivity : 0≤2*B)]
    exact mul_le_mul' le_rfl hE
  have hPt : eLpNorm g p (ν.restrict S)≤eLpNorm (F+(2*B) • E) p (ν.restrict S) := by
    apply eLpNorm_mono_ae_real ((measurable_ginibreHeatPrefixMaximum k (l+1)).comp hγ).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with x hx
    change ‖g x‖≤F x+2*B*E x
    rw [Real.norm_of_nonneg (show 0≤g x from ginibreHeatPrefixMaximum_nonneg (γ x))]
    have he := ginibreHeatPrefixMaximum_of_gauge_le x (γ x) (a x) (hGauge x hx) (hEndpoints x hx)
    exact he.trans_eq (by unfold E; ring)
  refine hPt.trans ((eLpNorm_add_le hp).trans ((add_le_add hF hE').trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NHBandPoisson
