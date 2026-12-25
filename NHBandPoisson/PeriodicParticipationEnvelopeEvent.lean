module

public import NHBandPoisson.PeriodicCenteredEigenlineLocalization
public import NHBandPoisson.PeriodicRadialRankCircleProfileLimit
public import NHBandPoisson.PeriodicFullParticipationReadout

/-! Transfer the simultaneous ring localization bound to sampled radial
ranks, at the maximizing blocks chosen by their anchor law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix Topology ComplexConjugate

namespace NHBandPoisson

theorem eventually_exists_ringParticipationEnvelopeEvent
    {δ K : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hK : 0 ≤ K)
    (W L : ℕ → ℕ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    ∃ C > 0, ∃ a > 0, ∃ E : ∀ n, Set (BandMatrix (W n) (L n)),
      (∀ n, MeasurableSet (E n)) ∧
      ∀ᶠ n in atTop, (matrixLaw (W n) (L n)).real (E n)ᶜ ≤ C * ((W n * L n : ℕ) : ℝ) ^ (-(1 : ℝ)) ∧
        ∀ A ∈ E n, ∀ (left : Bool) (eigenvalue : ℂ) (v : BandVector (W n) (L n)) (c : Fin (L n)),
          totalMass v = 1 → eigenvalue ∈ bulk δ → RightEigenpair (if left then Aᴴ else A) eigenvalue v →
          IsBlockMassMaximizer (blockMass v) c →
          1 - ((W n * L n : ℕ) : ℝ) * (((W n * L n : ℕ) : ℝ) ^ (-K)) ^ 2 ≤
            ∑ b ∈ cyclicBlockBall c (poissonCollarBlocks a (W n) (W n * L n)), blockMass v b := by
  intro _
  obtain ⟨C, hC, c, hc, hAll⟩ := corollary3_7_ring_and_open hδ hδ'
  let a := ((390 : ℝ) + (K + 1)) / c
  have ha : 0 < a := by dsimp [a]; positivity
  have haEq : c * a = 390 + (K + 1) := by dsimp [a]; field_simp
  let N n := W n * L n
  let E (n : ℕ) := {E : Set (BandMatrix (W n) (L n)) // MeasurableSet E ∧
    ((Real.exp c ≤ (N n : ℝ)) →
      (matrixLaw (W n) (L n)).real Eᶜ ≤ C * (N n : ℝ) ^ (-(1 : ℝ)) ∧
      ∀ A ∈ E, ∀ (left : Bool) (eigenvalue : ℂ) (v : BandVector (W n) (L n)) (b : Fin (L n)),
        totalMass v = 1 → eigenvalue ∈ bulk δ → RightEigenpair (if left then Aᴴ else A) eigenvalue v →
        IsBlockMassMaximizer (blockMass v) b →
        1 - (N n : ℝ) * ((N n : ℝ) ^ (-K)) ^ 2 ≤
          ∑ j ∈ cyclicBlockBall b (poissonCollarBlocks a (W n) (N n)), blockMass v j)}
  have hE (n : ℕ) : Nonempty (E n) := by
    let w := W n
    let l := L n
    let m := l - 3
    have hl : 4 ≤ l := hL n
    have hm : m + 3 = l := by dsimp [m]; omega
    have hw : 0 < w := hW n
    let T (l' : ℕ) := ∃ (_ : NeZero l') (_ : NeZero (l' * w)) (S : Set (BandMatrix w l')), MeasurableSet S ∧
      matrixLaw w l' Sᶜ ≤ ENNReal.ofReal (C * ((w * l' : ℕ) : ℝ) ^ (-(1 : ℝ))) ∧
      ∀ A ∈ S, HasBulkEigenvectorEnvelopes cyclicSiteDistance δ (Real.exp c * ((w * l' : ℕ) : ℝ) ^ (390 : ℝ)) c A
    have hT : T (m + 3) := by
      have hl' : 4 ≤ m + 3 := hm.symm ▸ hl
      obtain ⟨S, hS, hProb, hEnv⟩ := (hAll 1 one_pos).2 w m hw hl' (w * (m + 3)) le_rfl
      refine ⟨⟨by omega⟩, ⟨Nat.mul_ne_zero (by omega) hw.ne'⟩, S, hS, hProb, ?_⟩
      simpa only [show (1 : ℝ) + 389 = 390 by norm_num] using hEnv
    obtain ⟨_, _, S, hS, hProb, hEnv⟩ := (show T l from hm ▸ hT)
    let : NeZero (l * w) := ⟨Nat.mul_ne_zero (by omega) hw.ne'⟩
    let r := poissonCollarBlocks a w (N n)
    let D := Real.exp c * (N n : ℝ) ^ (390 : ℝ)
    have hNpos : 0 < N n := Nat.mul_pos hw (by omega)
    have hNreal : (0 : ℝ) < N n := by exact_mod_cast hNpos
    refine ⟨⟨S, hS, fun hExp ↦ ⟨?_, ?_⟩⟩⟩
    · rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hProb).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    · intro A hA left eigenvalue v b hv heigenvalue hPair hMax
      have hBound := envelope_at_poissonCollarBlocks_sub_one_le haEq hc.le hw hNpos
      have hTail : D * Real.exp (-c * (r : ℝ) / (w : ℝ)) ≤ (N n : ℝ) ^ (-K) := by
        have hExpLe : -c * (r : ℝ) / (w : ℝ) ≤ -c * ((r - 1 : ℕ) : ℝ) / (w : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.sub_le r 1) (neg_nonpos.mpr hc.le)
        calc
          _ ≤ Real.exp c * (N n : ℝ) ^ (-(K + 1)) :=
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpLe) (by positivity)).trans hBound
          _ ≤ (N n : ℝ) * (N n : ℝ) ^ (-(K + 1)) :=
            mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg hNreal.le _)
          _ = _ := by
            nth_rw 1 [← Real.rpow_one (N n : ℝ)]
            rw [← Real.rpow_add hNreal]
            congr 1
            ring
      have hPair' : ∃ eigenvalue' ∈ bulk δ, RightEigenpair A eigenvalue' v ∨ LeftEigenpair A eigenvalue' v := by
        cases left
        · exact ⟨eigenvalue, heigenvalue, Or.inl hPair⟩
        · change RightEigenpair Aᴴ eigenvalue v at hPair
          have heigenvalue' : conj eigenvalue ∈ bulk δ := by
            change ‖eigenvalue‖ ^ 2 ≤ 1 - δ at heigenvalue
            change ‖conj eigenvalue‖ ^ 2 ≤ 1 - δ
            rwa [Complex.norm_conj]
          have hLeft : LeftEigenpair A (conj eigenvalue) v := by
            simpa only [LeftEigenpair, Complex.conjCLE_apply, starRingEnd_apply, star_star] using hPair
          exact ⟨conj eigenvalue, heigenvalue', Or.inr hLeft⟩
      obtain ⟨eigenvalue', heigenvalue', he⟩ := hPair'
      let x : Site w l := (b, ⟨0, hw⟩)
      apply blockBallMass_ge_of_uniform_tail hv
      intro y hy
      have hDist : w * r ≤ cyclicSiteDistance x y := outside_cyclicBlockBall_siteDistance_ge hy
      exact (hEnv A hA eigenvalue' heigenvalue' v v hv hv he he x y hMax).trans
        ((cyclicSiteEnvelope_le_of_dist hw (show 0 ≤ D by positivity) hc.le hDist).trans hTail)
  let S n := (Classical.choice (hE n)).val
  refine ⟨C, hC, a, ha, S, fun n ↦ (Classical.choice (hE n)).property.1, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop (Real.exp c)] with n hn
  exact (Classical.choice (hE n)).property.2 hn

end NHBandPoisson
