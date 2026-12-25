module

public import NHBandPoisson.ExpandedQUEVector

/-! A uniform form of the logarithmic estimate in Corollary 1.7.
Diagonal selection puts the constants before the choices of dimensions
and matrix family. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

universe u

/-- The finite product norm is the maximum of the absolute values of the
centered forms. It is zero for an empty family. -/
def expandedQUEFamilyError {W L : ℕ} {J : Type*} [Fintype J]
    (A : J → BandMatrix W L) (v : BandVector W L) : ℝ :=
  relativeBlockError v + ‖fun j ↦ expandedQUEForm (A j) v‖

def ExpandedQUEFamilyBound {W L : ℕ} (δ D C : ℝ) {J : Type*} [Fintype J]
    (A : J → BandMatrix W L) : Prop :=
  ∃ E : Set (BandMatrix W L), MeasurableSet E ∧
    matrixLaw W L Eᶜ ≤ ENNReal.ofReal (C * ((W*L:ℕ):ℝ)^(-D)) ∧
    ∀ X ∈ E, ∀ z ∈ bulk δ, ∀ v : BandVector W L, totalMass v = 1 →
      RightEigenpair X z v ∨ LeftEigenpair X z v →
      expandedQUEFamilyError A v ≤ C * delocalizationMassAmplitude W L

private structure QUEFamily (C : ℝ) where
  w : ℕ
  L : ℕ
  hL : 4 ≤ L
  J : Type u
  fintype : Fintype J
  A : J → BandMatrix (w+1) L
  hA : ∀ j, (A j).IsHermitian
  hOp : ∀ j, ‖A j‖ ≤ 1
  hCard : (@Fintype.card J fintype : ℝ) ≤ (((w+1)*L:ℕ):ℝ)^C

attribute [local instance] QUEFamily.fintype

private theorem QUEFamily.diagonal {δ C D : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hC : 0<C) (hD : 0<D)
    (F : ℕ → QUEFamily.{u} C)
    (hN : Tendsto (fun n ↦ ((F n).w+1)*(F n).L) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((F n).w + 1 : ℝ)^2 /
      (((((F n).w+1)*(F n).L:ℕ):ℝ)*Real.log ((((F n).w+1)*(F n).L:ℕ):ℝ))) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ExpandedQUEFamilyBound δ D ((n+1:ℕ):ℝ) (F n).A := by
  let (n : ℕ) : Fintype (F n).J := (F n).fintype
  obtain ⟨K,hK,E,hE,⟨B,hB,hTail⟩,H⟩ :=
    ginibreQUE_polynomial_family_all_unit_eigenvectors hδ hδ' hC hD
      (fun n ↦ (F n).hL) hN hScale (fun n ↦ (F n).J) (fun n ↦ (F n).A)
      (fun n ↦ (F n).hA) (fun n ↦ (F n).hOp) (fun n ↦ (F n).hCard)
  filter_upwards [hTail,tendsto_natCast_atTop_atTop.eventually_ge_atTop B,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*K)] with n hn hBn hKn
  have hBn := hBn.trans (Nat.cast_le.mpr (Nat.le_succ n))
  have hKn := hKn.trans (Nat.cast_le.mpr (Nat.le_succ n))
  refine ⟨E n,hE n,hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBn
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))),?_⟩
  intro X hX z hz v hv he
  let s := delocalizationMassAmplitude ((F n).w+1) (F n).L
  have hs : 0 ≤ s := by unfold s delocalizationMassAmplitude; positivity
  obtain ⟨hMass,hForms⟩ := H n X hX z hz v hv he
  refine le_trans (b := 2*K*s) ?_ (mul_le_mul_of_nonneg_right hKn hs)
  unfold expandedQUEFamilyError
  rw [mul_assoc,add_comm,← le_sub_iff_add_le]
  have hpos : 0 ≤ 2*(K*s) - relativeBlockError v :=
    sub_nonneg.mpr (hMass.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  refine (pi_norm_le_iff_of_nonneg hpos).mpr ?_
  intro j
  rw [norm_expandedQUEForm ((F n).hA j), le_sub_iff_add_le,add_comm]
  exact hForms j

theorem expandedQUE_family_uniform {δ C D : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hC : 0<C) (hD : 0<D) :
    ∃ k : ℕ, 0 < k ∧ ∀ W L : ℕ, 1 ≤ W → 4 ≤ L → k ≤ W * L →
      (k:ℝ) ≤ (W:ℝ)^2 / (((W*L:ℕ):ℝ) * Real.log ((W*L:ℕ):ℝ)) →
      ∀ (J : Type u) [Fintype J] (A : J → BandMatrix W L),
      (∀ j, (A j).IsHermitian) → (∀ j, ‖A j‖ ≤ 1) →
      (Fintype.card J:ℝ) ≤ ((W*L:ℕ):ℝ)^C → ExpandedQUEFamilyBound δ D k A := by
  have h : ∃ k : ℕ, 0 < k ∧ ∀ F : QUEFamily.{u} C, k ≤ (F.w+1)*F.L →
      (k:ℝ) ≤ (F.w + 1 : ℝ)^2 / ((((F.w+1)*F.L:ℕ):ℝ)*Real.log (((F.w+1)*F.L:ℕ):ℝ)) →
      ExpandedQUEFamilyBound δ D k F.A := by
    by_contra! h
    choose F hN hR hFail using fun n : ℕ ↦ h (n+1) (Nat.succ_pos n)
    have hN' := tendsto_atTop_mono (fun n ↦ (Nat.le_succ n).trans (hN n)) tendsto_id
    have hR' := tendsto_atTop_mono (fun n ↦ (Nat.cast_le.mpr (Nat.le_succ n)).trans (hR n))
      tendsto_natCast_atTop_atTop
    obtain ⟨n,hn⟩ := (QUEFamily.diagonal hδ hδ' hC hD F hN' hR').exists
    exact hFail n hn
  obtain ⟨k,hk',hk⟩ := h
  refine ⟨k,hk',?_⟩
  intro W L hW hL hN hR J inst A hA hOp hCard
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le' hW
  rw [Nat.cast_succ] at hR
  exact hk ⟨w,L,hL,J,inst,A,hA,hOp,hCard⟩ hN hR

end NHBandPoisson
