module

public import NHBandPoisson.GinibreClosedAngularChartTests
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Positive weighted chart identities for continuous tests determine
the transported measure and therefore apply to measurable tests. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

namespace NHBandPoisson

private theorem ginibre_map_withDensity_of_continuous_tests
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [HasOuterApproxClosed Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω→Ω) (hT : Measurable T)
    (f g : Ω→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ x,0≤f x) (hg₀ : ∀ x,0≤g x)
    (hEq : ∀ φ : Ω →ᵇ ℝ,(∫ x,f x*φ x ∂μ)=∫ x,g x*φ (T x) ∂μ) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))).map T=
      μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  let ρ := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  change (∫ x,φ x ∂ν.map T)=∫ x,φ x ∂ρ
  rw [integral_map hT.aemeasurable φ.continuous.aestronglyMeasurable]
  unfold ν ρ
  rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _,
    integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (hg₀ _),ENNReal.toReal_ofReal (hf₀ _),smul_eq_mul]
  exact (hEq φ).symm


local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

set_option maxHeartbeats 9500000 in
theorem exists_ginibreClosedAngularChartMeasureTransport (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ δ>0,∀ l : ℕ,∀ q∈Icc (0:ℝ) qMax,
      let p := (finRotate (l+1)).symm
      let β := ginibreAngularIncrementWeight q
      let T := ginibreCyclicCoordinateTransfer (k:=k) p β (1-β)
      let J := ginibreCyclicHaarJacobian (k:=k) p β (1-β)
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) δ
      let Ω := Fin (l+1)→G[k]
      let μ := (Measure.pi (fun _ : Fin l ↦ H[k])).map ginibreClosedIncrements
      ∀ s : Set V[k,l],IsCompact s → s⊆S →
      ContinuousOn T s → ContinuousOn J s → (∀ x∈s,0<J x) → InjOn E s → InjOn (E ∘ T) s →
      ∀ w : V[k,l]→ℝ,ContinuousOn w s → (∀ x∈s,0≤w x) →
      (∀ x∈s,w x≠0 → E x∈interior (E '' s) ∧ E (T x)∈interior (E '' (T '' s))) →
      ∀ ρ : Ω→Ω,Measurable ρ → (∀ x∈s,w x≠0 → ρ (E (T x))=E x) →
      ∃ f g : Ω→ℝ,Continuous f ∧ Continuous g ∧
        f.support⊆E '' s ∧ g.support⊆E '' (T '' s) ∧
        (∀ x∈s,f (E x)=w x ∧ g (E (T x))=w x/J x) ∧
        (μ.withDensity (fun y ↦ ENNReal.ofReal (g y))).map ρ=
          μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
  obtain ⟨δ,hδ,H⟩ := exists_ginibreClosedAngularChartTests k hk hq₀ hq₁
  refine ⟨δ,hδ,?_⟩
  intro l q hq p β T J E S Ω μ s hs hSub hT hJ hJ₀ hE hET w hw hw₀ hInside ρ hρ hPre
  let ν := Measure.pi (fun _ : Fin l ↦ H[k])
  let c := @ginibreClosedIncrements G[k] _ l
  have hc : Measurable c := measurable_ginibreClosedIncrements l
  have hC : Continuous E := continuous_ginibreProductExponential
  have hW : ContinuousOn (fun x : V[k,l] ↦ (w x:ℂ)) s :=
    Complex.continuous_ofReal.comp_continuousOn hw
  obtain ⟨F,G,hF,hG,hFS,hGS,hFG,_⟩ :=
    H l q hq s hs hSub hT hJ hJ₀ hE hET _ hW
      (fun x hx hn ↦ hInside x hx (Complex.ofReal_ne_zero.mp hn))
  let f (y : Ω) := (F y).re
  let g (y : Ω) := (G y).re
  have hf : Continuous f := Complex.continuous_re.comp hF
  have hg : Continuous g := Complex.continuous_re.comp hG
  have hFS' : f.support⊆E '' s := by
    intro y hy
    apply hFS
    exact fun h ↦ hy (by simp [f,h])
  have hGS' : g.support⊆E '' (T '' s) := by
    intro y hy
    apply hGS
    exact fun h ↦ hy (by simp [g,h])
  have hOn (x : V[k,l]) (hx : x∈s) : f (E x)=w x ∧ g (E (T x))=w x/J x := by
    rcases hFG x hx with ⟨h₁,h₂⟩
    change F (E x)=(w x:ℂ) at h₁
    change G (E (T x))=(w x:ℂ)/(J x:ℂ) at h₂
    constructor
    · simp only [f,h₁,Complex.ofReal_re]
    · simp only [g,h₂,← Complex.ofReal_div,Complex.ofReal_re]
  have hf₀ (y : Ω) : 0≤f y := by
    by_cases h : y∈E '' s
    · obtain ⟨x,hx,rfl⟩ := h
      rw [(hOn x hx).1]
      exact hw₀ x hx
    · rw [Function.support_subset_iff'.mp hFS' y h]
  have hg₀ (y : Ω) : 0≤g y := by
    by_cases h : y∈E '' (T '' s)
    · obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := h
      rw [(hOn x hx).2]
      exact div_nonneg (hw₀ x hx) (hJ₀ x hx).le
    · rw [Function.support_subset_iff'.mp hGS' y h]
  refine ⟨f,g,hf,hg,hFS',hGS',hOn,?_⟩
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  apply ginibre_map_withDensity_of_continuous_tests μ ρ hρ f g hf hg hf₀ hg₀
  intro φ
  let v (x : V[k,l]) := ((w x*φ (E x):ℝ):ℂ)
  have hv : ContinuousOn v s := Complex.continuous_ofReal.comp_continuousOn
    (hw.mul ((φ.continuous.comp hC).continuousOn))
  obtain ⟨F₁,G₁,hF₁,hG₁,hF₁S,hG₁S,h₁,hInt⟩ :=
    H l q hq s hs hSub hT hJ hJ₀ hE hET v hv
      (fun x hx hn ↦ hInside x hx fun h ↦ hn (by simp [v,h]))
  have hAllF (y : Ω) : (F₁ y).re=f y*φ y := by
    by_cases h : y∈E '' s
    · obtain ⟨x,hx,rfl⟩ := h
      rw [(h₁ x hx).1,(hOn x hx).1]
      exact Complex.ofReal_re _
    · rw [Function.support_subset_iff'.mp hF₁S y h,Function.support_subset_iff'.mp hFS' y h]
      simp
  have hAllG (y : Ω) : (G₁ y).re=g y*φ (ρ y) := by
    by_cases h : y∈E '' (T '' s)
    · obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := h
      rw [(h₁ x hx).2,(hOn x hx).2]
      simp only [v,← Complex.ofReal_div,Complex.ofReal_re]
      by_cases hwx : w x=0
      · simp [hwx]
      · rw [hPre x hx hwx]
        ring
    · rw [Function.support_subset_iff'.mp hG₁S y h,Function.support_subset_iff'.mp hGS' y h]
      simp
  have hI : (∫ y,F₁ y ∂μ)=∫ y,G₁ y ∂μ := by
    change (∫ y,F₁ y ∂ν.map c)=∫ y,G₁ y ∂ν.map c
    rw [integral_map hc.aemeasurable hF₁.aestronglyMeasurable,
      integral_map hc.aemeasurable hG₁.aestronglyMeasurable]
    exact hInt
  have hFInt : Integrable F₁ μ := hF₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGInt : Integrable G₁ μ := hG₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ y,(F₁ y).re ∂μ := integral_congr_ae (ae_of_all _ fun y ↦ (hAllF y).symm)
    _ = (∫ y,F₁ y ∂μ).re := integral_re hFInt
    _ = (∫ y,G₁ y ∂μ).re := congrArg Complex.re hI
    _ = ∫ y,(G₁ y).re ∂μ := (integral_re hGInt).symm
    _ = _ := integral_congr_ae (ae_of_all _ hAllG)

end NHBandPoisson
