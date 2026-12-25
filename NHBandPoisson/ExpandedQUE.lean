module

public import NHBandPoisson.ExpandedQUEMoment
public import NHBandPoisson.ExpandedQUELocal
public import NHBandPoisson.ExpandedQUEFamily
public import NHBandPoisson.ExpandedQUELift

/-! Corollary 1.7 of the expanded paper. The width and number of blocks
are actual dimensions. The three conclusions are uniform in the bulk. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

universe u

def ExpandedQUEMoment (δ : ℝ) : Prop :=
  ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∃ C > (0:ℝ),
    ∀ W L : ℕ → ℕ, (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop →
    ∀ᶠ n in atTop, ∀ A : BandMatrix (W n) (L n), A.IsHermitian → ‖A‖ ≤ 1 →
    ∀ left : Bool,
      (∀ z ∈ bulk δ,
        let μ := expandedQUEKernel (W n) (L n) left z
        IsProbabilityMeasure μ ∧
        (∃ Q : Measure (BandVector (W n) (L n)), IsProbabilityMeasure Q ∧
          (∀ᵐ v ∂Q, totalMass v = 1) ∧ Q.map lineProjector = μ) ∧
        ∀ Q : Measure (BandVector (W n) (L n)), Q.map lineProjector = μ →
          eLpNorm relativeBlockError p Q + eLpNorm (expandedQUEForm A) p Q ≤
            ENNReal.ofReal (C * ginibreCorrelationErrorScale (W n) (L n))) ∧
      (⨆ z ∈ bulk δ, expandedQUEErrorLp p A (expandedQUEKernel (W n) (L n) left z)) ≤
        ENNReal.ofReal (C * ginibreCorrelationErrorScale (W n) (L n))

theorem expandedQUE_equation_1_4 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ExpandedQUEMoment δ := by
  intro p hp hp'
  obtain ⟨W₀,η,C,hη,hC,H⟩ := expandedQUE_moment_uniform hδ hδ' hp hp'
  refine ⟨C,hC,?_⟩
  intro W L hL hw
  have hWidth := eventually_large_ringGinibreWidth hw
    (Eventually.of_forall fun n ↦ show 0 < L n by have := hL n; omega) (Nat.succ_pos W₀)
  have hSmall := (tendsto_ginibreCorrelationErrorScale_zero W L hw).eventually_le_const
    (Real.sqrt_pos.mpr hη)
  filter_upwards [hWidth,hSmall] with n hW hs A hA hOp left
  rw [ginibreCorrelationErrorScale_eq_sqrt_ratio hW.1] at hs
  have he := H (hL n) ((Nat.le_succ W₀).trans hW.2.2)
    ((Real.sqrt_le_sqrt_iff hη.le).mp hs) A hA hOp left
  refine ⟨?_,iSup₂_le fun z hz ↦ (he z hz).2⟩
  intro z hz μ
  refine ⟨(he z hz).1,expandedQUE_unit_lift hW.1 (hL n) left z,?_⟩
  intro Q hQ
  rw [← expandedQUEErrorLp_unit p hA,hQ]
  exact (he z hz).2

def ExpandedQUELocal (δ : ℝ) : Prop :=
  ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop →
    ∀ (A : ∀ n, BandMatrix (W n) (L n)), (∀ n, (A n).IsHermitian) → (∀ n, ‖A n‖ ≤ 1) →
    ∀ (R : ℝ) (m : ℕ), ∀ ε > (0:ℝ), ∃ K > 0, ∀ᶠ n in atTop, ∀ a ∈ bulk δ,
      ∃ E : Set (BandMatrix (W n) (L n)), MeasurableSet E ∧
        (matrixLaw (W n) (L n)).real Eᶜ ≤ ε ∧
        ∀ X ∈ E, ∀ z : ℂ,
          ‖z-a‖ ≤ R / ginibreUnfoldingScale (W n) (L n) ∨
            ginibreCloserEigenvalueCount a z X < m →
          ∀ v : BandVector (W n) (L n), totalMass v = 1 →
          RightEigenpair X z v ∨ LeftEigenpair X z v →
          relativeBlockError v + ‖expandedQUEForm (A n) v‖ ≤
            K * ginibreCorrelationErrorScale (W n) (L n)

def ExpandedQUEFamily (δ : ℝ) : Prop :=
  ∀ C D : ℝ, 0 < C → 0 < D → ∃ K > (0:ℝ),
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)^2 /
      (((W n*L n:ℕ):ℝ) * Real.log ((W n*L n:ℕ):ℝ))) atTop atTop →
    ∀ᶠ n in atTop, ∀ (J : Type u) [Fintype J] (A : J → BandMatrix (W n) (L n)),
      (∀ j, (A j).IsHermitian) → (∀ j, ‖A j‖ ≤ 1) →
      (Fintype.card J:ℝ) ≤ ((W n*L n:ℕ):ℝ)^C → ExpandedQUEFamilyBound δ D K A

theorem expanded_corollary_1_7 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ExpandedQUEMoment δ ∧ ExpandedQUELocal δ ∧ ExpandedQUEFamily.{u} δ := by
  refine ⟨expandedQUE_equation_1_4 hδ hδ',
    fun _ _ hW hL hWide ↦ expandedQUE_local hδ hδ' hW hL hWide,?_⟩
  intro C D hC hD
  obtain ⟨k,hk,H⟩ := expandedQUE_family_uniform.{u} hδ hδ' hC hD
  refine ⟨k,Nat.cast_pos.mpr hk,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [hN.eventually_ge_atTop k, hScale.eventually_ge_atTop k] with n hn hs
  exact H _ _ (hW n) (hL n) hn hs

end NHBandPoisson
