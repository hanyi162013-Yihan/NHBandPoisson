module

public import NHBandPoisson.PeriodicCenteredEigenlineLaw
public import NHBandPoisson.PeriodicCutEigenvectorEnvelope

/-! The finite law centered at a maximizing block retains a
quantitative eigenvector envelope measured about block zero. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix Classical ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

theorem orientedLineMaximizerWeight_le_one (left : Bool) (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) (b : Fin L) :
    orientedLineMaximizerWeight left A j b ≤ 1 := by
  rw [← sum_orientedLineMaximizerWeight (NeZero.pos L) left A j]
  exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ b)

theorem centeredEigenlineLaw_le_smul (left : Bool) (j : Fin (Fintype.card (Site W L))) :
    centeredEigenlineLaw left j ≤ (L : ℝ≥0∞) • matrixLaw W L := by
  rw [centeredEigenlineLaw]
  gcongr
  calc
    _ ≤ (matrixLaw W L).withDensity (1 : BandMatrix W L → ℝ≥0∞) :=
      withDensity_mono (ae_of_all _ fun A ↦ orientedLineMaximizerWeight_le_one left A j 0)
    _ = _ := withDensity_one

def CenteredEigenlineLocalized (δ : ℝ) (r : ℕ) (t : ℝ) (left : Bool)
    (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) : Prop :=
  let B := if left then Aᴴ else A
  orderedEigenvalues B j ∈ bulk δ →
    ∃ v : BandVector W L, totalMass v = 1 ∧ RightEigenpair B (orderedEigenvalues B j) v ∧
      orderedRightLine B j = lineProjector v ∧ IsBlockMassMaximizer (blockMass v) 0 ∧
      (∀ y : Site W L, y.1 ∉ cyclicBlockBall 0 r → ‖v y‖ ≤ t) ∧
      1 - (W * L : ℕ) * t^2 ≤ ∑ b ∈ cyclicBlockBall 0 r, blockMass v b

theorem measurableSet_centeredEigenlineLocalized (δ : ℝ) (r : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (left : Bool) (j : Fin (Fintype.card (Site W L))) :
    MeasurableSet {A : BandMatrix W L | CenteredEigenlineLocalized δ r t left j A} := by
  let B (A : BandMatrix W L) := if left then Aᴴ else A
  let Q (A : BandMatrix W L) := orderedRightLine (B A) j
  let S := cyclicBlockBall (0 : Fin L) r
  let U := {A | orderedEigenvalues (B A) j ∈ bulk δ}
  let V := {A | (B A).charpoly.Separable}
  let M := ⋂ b : Fin L, {A | markedBlockMass (Q A) b ≤ markedBlockMass (Q A) 0}
  let T := ⋂ y : Site W L, {A | y.1 ∉ S → (Q A y y).re ≤ t^2}
  let H := {A | 1 - (W * L : ℕ) * t^2 ≤ ∑ b ∈ S, markedBlockMass (Q A) b}
  have hB : Measurable B := by
    cases left
    · exact measurable_id
    · exact (continuous_adjoint W L).measurable
  have hQ : Measurable Q := (measurable_orderedRightLine j).comp hB
  have hMass (b : Fin L) : Measurable (fun A ↦ markedBlockMass (Q A) b) :=
    (continuous_markedBlockMass b).measurable.comp hQ
  have hU : MeasurableSet U := by
    have hBulk : MeasurableSet (bulk δ) :=
      measurableSet_le (continuous_norm.pow 2).measurable measurable_const
    exact ((measurable_orderedEigenvalues.eval (a := j)).comp hB) hBulk
  have hV : MeasurableSet V := hB measurableSet_charpoly_separable
  have hM : MeasurableSet M := MeasurableSet.iInter fun b ↦ measurableSet_le (hMass b) (hMass 0)
  have hT : MeasurableSet T := by
    apply MeasurableSet.iInter
    intro y
    by_cases hy : y.1 ∈ S
    · simp [hy]
    · simp only [hy, not_false_eq_true, true_implies]
      exact measurableSet_le
        (Complex.continuous_re.measurable.comp ((hQ.eval (a := y)).eval (a := y))) measurable_const
  have hH : MeasurableSet H := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ (fun b _ ↦ hMass b))
  have he : {A : BandMatrix W L | CenteredEigenlineLocalized δ r t left j A} =
      Uᶜ ∪ (V ∩ (M ∩ (T ∩ H))) := by
    ext A
    constructor
    · intro h
      by_cases hA : A ∈ U
      · obtain ⟨v, hv, _, hP, hMax, hTail, hBall⟩ := h hA
        refine Or.inr ⟨?_, ?_⟩
        · change (B A).charpoly.Separable
          by_contra hSep
          have hZero : Q A = 0 := by simp [Q, orderedRightLine, hSep]
          have hSum : (∑ b : Fin L, markedBlockMass (Q A) b) = 1 := by
            rw [show Q A = lineProjector v from hP]
            simp only [markedBlockMass_lineProjector]
            exact hv
          simp [markedBlockMass, hZero] at hSum
        · have hQv : Q A = lineProjector v := hP
          refine ⟨?_, ?_, ?_⟩
          · simpa only [M, Set.mem_iInter, Set.mem_ofPred_eq, hQv, markedBlockMass_lineProjector, IsBlockMassMaximizer] using hMax
          · simpa only [T, Set.mem_iInter, Set.mem_ofPred_eq, hQv, lineProjector_apply_diag,
              sq_le_sq₀ (norm_nonneg _) ht] using hTail
          · simpa only [H, Set.mem_ofPred_eq, hQv, markedBlockMass_lineProjector] using hBall
      · exact Or.inl hA
    · rintro (hOut | ⟨hSep, hMax, hTail, hBall⟩) hIn
      · exact (hOut hIn).elim
      · obtain ⟨v, hv, he, hvQ⟩ := orderedRightLine_spec (show (B A).charpoly.Separable from hSep) j
        have hQv : Q A = lineProjector v := hvQ
        refine ⟨v, hv, he, hvQ, ?_, ?_, ?_⟩
        · simpa only [M, Set.mem_iInter, Set.mem_ofPred_eq, hQv, markedBlockMass_lineProjector, IsBlockMassMaximizer] using hMax
        · simpa only [T, Set.mem_iInter, Set.mem_ofPred_eq, hQv, lineProjector_apply_diag,
            sq_le_sq₀ (norm_nonneg _) ht] using hTail
        · simpa only [H, Set.mem_ofPred_eq, hQv, markedBlockMass_lineProjector] using hBall
  rw [he]
  exact hU.compl.union (hV.inter (hM.inter (hT.inter hH)))

theorem centeredEigenlineLocalized_of_envelope [NeZero (L * W)] (hW : 0 < W)
    {A : BandMatrix W L} {δ D c t : ℝ} {r : ℕ}
    (hD : 0 ≤ D) (hc : 0 ≤ c) (ht : D * Real.exp (-c * (r : ℝ) / (W : ℝ)) ≤ t)
    (hEnv : HasBulkEigenvectorEnvelopes cyclicSiteDistance δ D c A)
    (left : Bool) (j : Fin (Fintype.card (Site W L))) {v : BandVector W L}
    (hv : totalMass v = 1)
    (hE : RightEigenpair (if left then Aᴴ else A) (orderedEigenvalues (if left then Aᴴ else A) j) v)
    (hP : orderedRightLine (if left then Aᴴ else A) j = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) 0) :
    CenteredEigenlineLocalized δ r t left j A := by
  intro hEigenvalue
  have hPair : ∃ w ∈ bulk δ, RightEigenpair A w v ∨ LeftEigenpair A w v := by
    cases left
    · exact ⟨orderedEigenvalues A j, hEigenvalue, Or.inl hE⟩
    · change ‖orderedEigenvalues Aᴴ j‖^2 ≤ 1 - δ at hEigenvalue
      change RightEigenpair Aᴴ (orderedEigenvalues Aᴴ j) v at hE
      let w := conj (orderedEigenvalues Aᴴ j)
      have hw : w ∈ bulk δ := by
        change ‖conj (orderedEigenvalues Aᴴ j)‖^2 ≤ 1 - δ
        simpa only [Complex.norm_conj] using hEigenvalue
      have he : LeftEigenpair A w v := by
        simpa only [w, LeftEigenpair, Complex.conjCLE_apply, starRingEnd_apply, star_star] using hE
      exact ⟨w, hw, Or.inr he⟩
  obtain ⟨w, hw, hwv⟩ := hPair
  let center : Site W L := (0, ⟨0, hW⟩)
  have hTail (y : Site W L) (hy : y.1 ∉ cyclicBlockBall 0 r) : ‖v y‖ ≤ t := by
    have hDist : W * r ≤ cyclicSiteDistance center y :=
      outside_cyclicBlockBall_siteDistance_ge hy
    exact (hEnv w hw v v hv hv hwv hwv center y hMax).trans
      ((cyclicSiteEnvelope_le_of_dist hW hD hc hDist).trans ht)
  exact ⟨v, hv, hE, hP, hMax, hTail, blockBallMass_ge_of_uniform_tail hv hTail⟩

theorem centeredEigenlineLaw_localized (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (p K : ℝ) (hp : 0 < p) (hK : 0 < K) :
    ∃ C > 0, ∃ a > 0, ∃ N₀ : ℕ,
      ∀ W L : ℕ, 0 < W → ∀ hL : 4 ≤ L, N₀ ≤ W * L →
        let : NeZero L := ⟨by omega⟩
        ∀ (left : Bool) (j : Fin (Fintype.card (Site W L))),
          centeredEigenlineLaw left j {A |
            ¬ CenteredEigenlineLocalized δ (poissonCollarBlocks a W (W * L))
              (((W * L : ℕ) : ℝ)^(-K)) left j A} ≤ ENNReal.ofReal (C * ((W * L : ℕ) : ℝ)^(-p)) := by
  obtain ⟨C, hC, c, hc, hAll⟩ := corollary3_7_ring_and_open hδ hδ'
  let a := (p + 1 + 389 + (K + 1)) / c
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp c)
  refine ⟨C, hC, a, ha, N₀, ?_⟩
  intro W L hW hL hN
  dsimp only
  intro left j
  let : NeZero L := ⟨by omega⟩
  let : NeZero (L * W) := ⟨Nat.mul_ne_zero (NeZero.ne L) hW.ne'⟩
  let N := W * L
  have hNpos : 0 < N := Nat.mul_pos hW (NeZero.pos L)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hExp : Real.exp c ≤ (N : ℝ) := hN₀.le.trans (by exact_mod_cast hN)
  have haEq : c * a = (p + 1 + 389) + (K + 1) := by
    dsimp [a]
    field_simp
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 3 := ⟨L - 3, by omega⟩
  obtain ⟨E, _, hProb, hEnv⟩ := (hAll (p + 1) (by positivity)).2 W m hW hL N le_rfl
  let r := poissonCollarBlocks a W N
  let D := Real.exp c * (N : ℝ)^(p + 1 + 389)
  have hBound := envelope_at_poissonCollarBlocks_sub_one_le haEq hc.le hW hNpos
  have hTail : D * Real.exp (-c * (r : ℝ) / (W : ℝ)) ≤ (N : ℝ)^(-K) := by
    have hR : (r - 1 : ℕ) ≤ r := Nat.sub_le ..
    have hExpLe : -c * (r : ℝ) / (W : ℝ) ≤ -c * ((r - 1 : ℕ) : ℝ) / (W : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hR) (neg_nonpos.mpr hc.le)
    calc
      _ ≤ Real.exp c * (N : ℝ)^(-(K + 1)) :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpLe)
          (show 0 ≤ D by positivity)).trans hBound
      _ ≤ (N : ℝ) * (N : ℝ)^(-(K + 1)) :=
        mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg hNreal.le _)
      _ = (N : ℝ)^(1 : ℝ) * (N : ℝ)^(-(K + 1)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hNreal]; ring_nf
  have hAE := ae_centeredEigenlineLaw_actualEigenline hW left j
  have hSubset : ∀ᵐ A ∂centeredEigenlineLaw left j,
      A ∈ {A | ¬ CenteredEigenlineLocalized δ r ((N : ℝ)^(-K)) left j A} → A ∈ Eᶜ := by
    filter_upwards [hAE] with A hA hBad
    intro hGood
    obtain ⟨v, hv, he, hP, hMax⟩ := hA
    exact hBad (centeredEigenlineLocalized_of_envelope hW (show 0 ≤ D by positivity) hc.le
      hTail (hEnv A hGood) left j hv he hP hMax)
  calc
    _ ≤ centeredEigenlineLaw left j Eᶜ := measure_mono_ae hSubset
    _ ≤ ((m + 3 : ℕ) : ℝ≥0∞) * matrixLaw W (m + 3) Eᶜ := centeredEigenlineLaw_le_smul left j Eᶜ
    _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (C * (N : ℝ)^(-(p + 1))) := by
      gcongr
      exact Nat.le_mul_of_pos_left _ hW
    _ = _ := by
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hNreal.le]
      congr 1
      rw [mul_left_comm (N : ℝ) C, show (N : ℝ) * (N : ℝ)^(-(p + 1)) = (N : ℝ)^(-p) by
        calc
          _ = (N : ℝ)^(1 : ℝ) * (N : ℝ)^(-(p + 1)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hNreal]; ring_nf]

end NHBandPoisson
