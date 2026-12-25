module

public import NHBandPoisson.CrossoverBulkSignedAngularHaarTransport
public import NHBandPoisson.CrossoverBulkSignedWeightedHeight

/-! The signed Haar formula for the physical hard angular cutoff, with the
radial and positive fields kept as auxiliary coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "Y[" k "," l "]" => Fin (l+1)→G[k]

def crossoverBulkAngularHeightCutoff {k l : ℕ} (A : Set Y[k,l]) (Y : Y[k,l]) : ℝ :=
  A.indicator (fun _ ↦ 1) (ginibreCyclicHeightIncrements Y)

theorem measurable_crossoverBulkAngularHeightCutoff {k l : ℕ} {A : Set Y[k,l]} (hA : MeasurableSet A) :
    Measurable (crossoverBulkAngularHeightCutoff A) :=
  (measurable_const.indicator hA).comp measurable_ginibreCyclicHeightIncrements

theorem crossoverBulkAngularHeightCutoff_mem_Icc {k l : ℕ} (A : Set Y[k,l]) (y : Y[k,l]) :
    crossoverBulkAngularHeightCutoff A y∈Icc (0:ℝ) 1 := by
  classical
  by_cases h : ginibreCyclicHeightIncrements y∈A
  · simp [crossoverBulkAngularHeightCutoff,indicator_of_mem h]
  · simp [crossoverBulkAngularHeightCutoff,indicator_of_notMem h]

set_option maxHeartbeats 3900000 in
theorem crossoverBulkPhysicalSignedHeight_prod {S : Type*} [MeasurableSpace S] {k l p : ℕ}
    (W q : ℝ) (κ : Measure S) [SFinite κ] (ν : Measure Y[k,l]) [SFinite ν]
    {T : Y[k,l]→Y[k,l]} (hT : Measurable T)
    {A : Set Y[k,l]} {D : Y[k,l]→ℝ≥0∞} (hD : Measurable D)
    (hOff : ∀ y∉A,D y=0)
    (hOn : ∀ y∈A,ginibreOrderedFinProduct y=1 → ∀ u,
      let B := ginibreRingOrdinaryAngularFactor W p q (ginibreClosedHeightReadout u y)
      D y=ENNReal.ofReal ‖B‖ ∧ B≠0)
    {c : ℝ≥0∞} (hc₀ : c≠0) (hc₁ : c≠⊤)
    (hMap : (ginibreClosedHaarIncrementMeasure (k+1) l).withDensity D=c • ν.map T)
    (P : Y[k,l]→ℂ)
    (hP : ∀ᵐ y ∂ν,∀ u,ginibreRingOrdinaryAngularPhase W p q
      (ginibreClosedHeightReadout u (T y))=P y)
    (F : S×Y[k,l]→ℂ) (hF : Measurable F) :
    let H := complexUnitaryHaar (Fin (k+1))
    let ω := Measure.pi (fun _ : Fin (l+1) ↦ H)
    let g (x : S×Y[k,l]) := (crossoverBulkAngularHeightCutoff A x.2:ℂ)*
      ginibreRingOrdinaryAngularFactor W p q x.2*F x
    let f (x : S×(G[k]×Y[k,l])) :=
      P x.2.2*F (x.1,ginibreClosedHeightReadout x.2.1 (T x.2.2))
    (Integrable g (κ.prod ω) ↔ Integrable f (κ.prod (H.prod ν))) ∧
      (∫ x,g x ∂κ.prod ω)=c.toReal • ∫ x,f x ∂κ.prod (H.prod ν) := by
  classical
  intro H ω g f
  let B (y : Y[k,l]) := ginibreRingOrdinaryAngularFactor W p q y
  let χ := crossoverBulkAngularHeightCutoff A
  let Q (y : Y[k,l]) := (χ y:ℂ)*B y
  let phase := ginibreRingOrdinaryAngularPhase (k:=k) (l:=l) W p q
  have hPhase : Measurable phase := measurable_ginibreRingOrdinaryAngularPhase _ _ _
  have hQ (y : Y[k,l]) :
      D (ginibreCyclicHeightIncrements y)<⊤ ∧ Q y=(D (ginibreCyclicHeightIncrements y)).toReal • phase y := by
    let z := ginibreCyclicHeightIncrements y
    by_cases hz : z∈A
    · have he : ginibreClosedHeightReadout (y 0) z=y := ginibreClosedHeightReadout_cyclicHeightIncrements y
      have h := hOn z hz (ginibreOrderedFinProduct_cyclicHeightIncrements y) (y 0)
      dsimp only at h
      rw [he] at h
      refine ⟨h.1.symm ▸ ENNReal.ofReal_lt_top,?_⟩
      have hχ : χ y=1 := indicator_of_mem hz _
      have hn : (‖B y‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h.2)
      change (χ y:ℂ)*B y=(D z).toReal • (B y/(‖B y‖:ℂ))
      rw [hχ,Complex.ofReal_one,one_mul,h.1,ENNReal.toReal_ofReal (norm_nonneg _),
        Complex.real_smul,← mul_div_assoc,mul_comm (‖B y‖:ℂ),mul_div_cancel_right₀ _ hn]
    · have hχ : χ y=0 := indicator_of_notMem hz _
      change D z<⊤ ∧ (χ y:ℂ)*B y=(D z).toReal • phase y
      rw [hOff z hz,hχ,Complex.ofReal_zero,zero_mul,ENNReal.toReal_zero,zero_smul]
      exact ⟨ENNReal.zero_lt_top,rfl⟩
  have h := crossoverBulkSignedWeightedHeight_prod κ ν hT hD hc₀ hc₁ hMap Q phase hPhase F hF (.of_forall hQ)
  dsimp only at h
  have hAe : (fun x : S×(G[k]×Y[k,l]) ↦
      phase (ginibreClosedHeightReadout x.2.1 (T x.2.2))*
        F (x.1,ginibreClosedHeightReadout x.2.1 (T x.2.2))) =ᵐ[κ.prod (H.prod ν)] f := by
    have h₀ := (Measure.quasiMeasurePreserving_snd (μ:=H) (ν:=ν)).ae hP
    have h₁ := (Measure.quasiMeasurePreserving_snd (μ:=κ) (ν:=H.prod ν)).ae h₀
    filter_upwards [h₁] with x hx
    change phase (ginibreClosedHeightReadout x.2.1 (T x.2.2))*_=P x.2.2*_
    exact congrArg (fun b : ℂ ↦ b*F (x.1,ginibreClosedHeightReadout x.2.1 (T x.2.2))) (hx x.2.1)
  exact ⟨h.1.trans (integrable_congr hAe),h.2.trans (congrArg (fun x : ℂ ↦ c.toReal • x)
    (integral_congr_ae hAe))⟩

end NHBandPoisson
