module

public import NHBandPoisson.PoissonDirectionKernel
public import NHBandPoisson.PoissonDirectionEstimate

/-! Section 6.2, Step 1. For both graphs the actual restricted resolvent column
has the projective null-line law conditionally on the exterior rows. The
clipped expectation (6.6) has no remaining analytic assumptions. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}


theorem directionLine_at {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    (e : Site W n ↪ Site W L) (w : ℂ) (hW : 0 < W)
    (hr : ∀ r : Fin L,MeasurePreserving (directionRefresh r) (μ.prod μ) μ)
    (hp : ∀ (a : Fin n) (y : Fin W), DirectionPlacement e a y)
    (he : ∀ {i : Site W n} {a : Fin n} {m : ℕ} {p : Fin (m+1)}
      (R : DirectionRows i a p), R.EntryLaw e μ)
    (i : Site W n) (a : Fin n) (hX : ∀ᵐ X ∂μ, DirectionReference e i a w X) :
    ∀ᵐ X ∂μ, DirectionLineLaw μ (fun Y ↦
      directionColumn e i a w (directionRefresh (e (a,i.2)).1 (X,Y))) w := by
  obtain ⟨k,hk,p,⟨R⟩⟩ := exists_directionRows i a
  have hXY := Measure.ae_ae_of_ae_prod
    ((hr (e (a,i.2)).1).quasiMeasurePreserving.ae hX)
  filter_upwards [hX,hXY] with X hx hxy
  obtain ⟨hs,ht,hn⟩ := hx
  obtain ⟨V,b,hV,hb,hM,hE,hsur⟩ := R.frame w _
    (R.generator_injective e (shiftedBandMatrix X w) hs ht hn)
  apply DirectionNullLaw.line
  refine ⟨k,hk.trans (Nat.le_succ _),p,V,R.shift w V,b,hV,hb,hM,hE,
    R.noise e V,DirectionRows.noise_law (he R) hW V hV,?_⟩
  filter_upwards [hxy] with Y hy
  obtain ⟨u,hu⟩ := R.refresh_span e w (hp _ _) X Y ht hy.2.1
  obtain ⟨v,hv⟩ := hsur u
  have hEq := hu.trans hv
  have hker := R.refresh_kernel e w (hp _ _) X Y hy V v hEq
  exact ⟨v,hker.1,hker.2,congrArg (WithLp.toLp 2) hEq⟩

theorem directionLines_of_entries {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    (e : Site W n ↪ Site W L) (w : ℂ) (hW : 0 < W)
    (hr : ∀ r : Fin L,MeasurePreserving (directionRefresh r) (μ.prod μ) μ)
    (hp : ∀ (a : Fin n) (y : Fin W), DirectionPlacement e a y)
    (he : ∀ {i : Site W n} {a : Fin n} {m : ℕ} {p : Fin (m+1)}
      (R : DirectionRows i a p), R.EntryLaw e μ)
    (ha : ∀ (i : Site W n) (a : Fin n), 0 < a.val → a.val+1 < n →
      ∀ᵐ X ∂μ, DirectionReference e i a w X) :
    DirectionLinesOn μ e w := by
  intro i a h0 h1
  exact directionLine_at e w hW hr hp he i a (ha i a h0 h1)

theorem directionLine_open (hW : 0 < W) (i : Site W n) (a : Fin n) (w : ℂ) :
    ∀ᵐ X ∂openMatrixLaw W n, DirectionLineLaw (openMatrixLaw W n)
      (fun Y ↦ revisedCoreOpenWindow i a w (directionRefresh a (X,Y))) w :=
  directionLine_at (Function.Embedding.refl _) w hW directionRefresh_openMatrixLaw
    directionPlacement_open (fun R ↦ R.entry_open) i a (directionReference_open hW i a w)

theorem direction_projective_laws : DirectionProjectiveLaws := by
  intro W n hW _ w
  constructor
  · exact directionLines_of_entries _ _ hW directionRefresh_openMatrixLaw
      directionPlacement_open (fun R ↦ R.entry_open)
      (fun i a _ _ ↦ directionReference_open hW i a w)
  · intro L s h
    exact directionLines_of_entries _ _ hW directionRefresh_matrixLaw
      (directionPlacement_ring s h) (fun R ↦ R.entry_ring s h)
      (fun i _ h0 h1 ↦ directionReference_ring hW i w s h h0 h1)

theorem direction_conditional {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    {e : Site W n ↪ Site W L} {w : ℂ} (h : DirectionLinesOn μ e w) (i : Site W n)
    (a : Fin n) (ha : 0 < a.val) (ha' : a.val+1 < n) :
    ∀ᵐ X ∂μ, ∀ {c : ℝ}, 0 < c → c ≤ 1 →
    ∀ (k : Fin n) (A : RevisedCoreMap W a k),
      (∫⁻ Y, directionObservable w c A (directionColumn e i a w
        (directionRefresh (e (a,i.2)).1 (X,Y))) ∂μ) ≤ ENNReal.ofReal (48/c^2) := by
  filter_upwards [h i a ha ha'] with X hX
  intro c hc hc' k A
  rw [show 48/c^2 = 3 * directionBound c by unfold directionBound; ring]
  exact hX.bound A hc hc'

theorem revisedCoreDirection_of_regularity (hr : DirectionRegularity) :
    RevisedCoreDirectionEstimate := revisedCoreDirection_of_projective direction_projective_laws hr

end NHBandPoisson

