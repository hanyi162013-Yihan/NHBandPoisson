module

public import NHBandPoisson.PinnedCandidateDecay
public import NHBandPoisson.FractionalProductEnvelope
public import NHBandPoisson.PinnedIntervalCandidateIdentity
public import NHBandPoisson.SiteMinorSpatialDecay
public import NHBandPoisson.PositiveLogFractionalMoment

/-! The physical row residual has a polynomial fractional moment and
therefore a logarithmic positive-log moment. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_pinnedRowResidual (z : ℂ) (i : Site W ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ pinnedRowResidual A z i) := by
  simp_rw [pinnedRowResidual_eq_action_sub]
  apply Measurable.sub_const _ z
  unfold Matrix.mulVec dotProduct
  exact Finset.measurable_fun_sum _ (fun j _ ↦
    (measurable_id.eval_matrix (i := i) (j := j)).mul (measurable_pinnedRowCandidate_value z i j))

private theorem ofReal_root_le_self {v : ℝ} (hv : 1≤v) : (ENNReal.ofReal v)^(1/2:ℝ)≤ENNReal.ofReal v := by
  rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hv) (by norm_num : (0:ℝ)≤1/2)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hv (by norm_num))

set_option maxHeartbeats 1200000 in
theorem exists_openPinnedRowResidual_fractionalMoment {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ p : ℝ, 0<p ∧ ∃ C≥1, ∀ W ℓ : ℕ, 0<W → ∀ z∈bulk δ, ∀ i : Site W ℓ,
      (∫⁻ A, ENNReal.ofReal (‖pinnedRowResidual A z i‖^p) ∂openMatrixLaw W ℓ)≤
        ENNReal.ofReal (C*((W*ℓ:ℕ):ℝ)^42) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hMinor⟩ := exists_siteMinor_spatialDecay_allWidths hδ hδ'
  let B := max 1 (6*max 1 C*Real.exp (c/2))
  have hB : 1≤B := le_max_left _ _
  refine ⟨q/2,by positivity,2*B+1,by linarith,?_⟩
  intro W ℓ hW z hz i
  let μ := openMatrixLaw W ℓ
  let M : ℝ := ((W*ℓ:ℕ):ℝ)
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hM : 1≤M := by
    change (1:ℝ)≤((W*ℓ:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW (Nat.zero_lt_of_lt i.1.isLt))
  have hWM : (W:ℝ)≤M := by
    change (W:ℝ)≤((W*ℓ:ℕ):ℝ)
    exact_mod_cast Nat.le_mul_of_pos_right W (Nat.zero_lt_of_lt i.1.isLt)
  have hz₁ : ‖z‖≤1 := by
    have hz₂ : ‖z‖^2≤1-δ := hz
    nlinarith [norm_nonneg z]
  have hV (j : Site W ℓ) : (∫⁻ A, scalarSquarePower (q/2) (pinnedRowCandidate A z i j) ∂μ)≤
      ENNReal.ofReal (B*(W:ℝ)^40) := by
    have hA := lintegral_pinnedRowCandidate_le_of_minorDecay OpenAdjacent
      (fun {_ _} h ↦ openAdjacent_comm.mp h) hW z i j openBlockDistance (openBlockDistance_self i.1)
      openBlockDistance_triangle (fun u hu ↦ openBlockDistance_le_one_of_adjacent (openAdjacent_comm.mp hu))
      (card_open_minorBlockNeighbors_le_two i.1) hq (by linarith) hc (ae_openMatrixLaw_supported W ℓ)
      ((hMinor W hW z hz).1 ℓ i)
    refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
    have hExp : Real.exp (-(c/2)*openBlockDistance j.1 i.1/W)≤1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    exact (mul_le_of_le_one_right (by positivity) hExp).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hE (j : Site W ℓ) : (∫⁻ A, scalarSquarePower (q/2) (A i j) ∂μ)≤ENNReal.ofReal (2*(W:ℝ)) := by
    by_cases hJ : OpenAdjacent i.1 j.1
    · exact lintegral_supportedBoxEntry_squarePower_le
        (fun p ↦ OpenAdjacent p.1.1 p.2.1) hW i j (fun _ _ ↦ hJ) (by positivity) (by linarith)
    · rw [lintegral_congr_ae (g := fun _ ↦ (0:ℝ≥0∞)) ?_,lintegral_zero]
      exact zero_le
      filter_upwards [ae_openMatrixLaw_supported W ℓ] with A hA
      rw [hA i j hJ]
      simp [scalarSquarePower,Real.zero_rpow (by positivity : (0:ℝ)<q/2).ne']
  have hProduct (j : Site W ℓ) :
      (∫⁻ A, scalarSquarePower (q/4) (A i j*pinnedRowCandidate A z i j) ∂μ)≤
        ENNReal.ofReal (2*B*(W:ℝ)^41) := by
    rw [show q/4=(q/2)/2 by ring]
    refine (lintegral_scalarSquarePower_mul_two_le μ _ _ (measurable_id.eval_matrix (i := i) (j := j))
      (measurable_pinnedRowCandidate_value z i j) (q/2)).trans ?_
    have hBW : 1≤B*(W:ℝ)^40 := by
      simpa only [one_mul] using mul_le_mul hB (one_le_pow₀ hw : 1≤(W:ℝ)^40) zero_le_one (by positivity)
    have hOne : 1≤2*(W:ℝ) := by linarith
    calc
      _ ≤ ENNReal.ofReal (2*(W:ℝ))*ENNReal.ofReal (B*(W:ℝ)^40) :=
        mul_le_mul'
          ((ENNReal.rpow_le_rpow (hE j) (by norm_num : (0:ℝ)≤1/2)).trans (ofReal_root_le_self hOne))
          ((ENNReal.rpow_le_rpow (hV j) (by norm_num : (0:ℝ)≤1/2)).trans (ofReal_root_le_self hBW))
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  let U (j : Site W ℓ) (A : BandMatrix W ℓ) :=
    scalarSquarePower (q/4) (A i j*pinnedRowCandidate A z i j)
  have hU (j : Site W ℓ) : Measurable (U j) :=
    (measurable_scalarSquarePower (q/4)).comp ((measurable_id.eval_matrix (i := i) (j := j)).mul
      (measurable_pinnedRowCandidate_value z i j))
  have hZ : scalarSquarePower (q/4) (-z)≤1 := by
    rw [scalarSquarePower_eq_ofReal_norm_rpow,norm_neg,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (norm_nonneg _) hz₁ (by positivity))
  have hPoint (A : BandMatrix W ℓ) :
      ENNReal.ofReal (‖pinnedRowResidual A z i‖^(q/2))≤(∑ j, U j A)+1 := by
    rw [← show 2*(q/4)=q/2 by ring,← scalarSquarePower_eq_ofReal_norm_rpow,
      pinnedRowResidual_eq_action_sub,sub_eq_add_neg]
    refine (scalarSquarePower_add_le (by positivity) (by linarith) _ _).trans (add_le_add ?_ hZ)
    unfold Matrix.mulVec dotProduct
    exact scalarSquarePower_finset_sum_le (by positivity) (by linarith) _ _
  calc
    _ ≤ ∫⁻ A, (∑ j, U j A)+1 ∂μ := lintegral_mono hPoint
    _ = (∑ j, ∫⁻ A, U j A ∂μ)+1 := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_finsetSum _ (fun j _ ↦ hU j)]
    _ ≤ (∑ _ : Site W ℓ, ENNReal.ofReal (2*B*(W:ℝ)^41))+1 :=
      add_le_add (Finset.sum_le_sum fun j _ ↦ hProduct j) le_rfl
    _ = ENNReal.ofReal (M*(2*B*(W:ℝ)^41)+1) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by positivity) zero_le_one]
      congr 1
      simp [M,Nat.mul_comm]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hPow : 1≤M^42 := one_le_pow₀ hM
      have hMono : M*(2*B*(W:ℝ)^41)≤2*B*M^42 := by
        rw [show (42:ℕ)=41+1 by decide,pow_succ]
        calc
          _ ≤ M*(2*B*M^41) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hWM 41) (by positivity))
            (by positivity)
          _ = _ := by ring
      change M*(2*B*(W:ℝ)^41)+1≤(2*B+1)*M^42
      nlinarith

theorem exists_openPinnedRowResidual_positiveLog_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ K>0, ∀ W ℓ : ℕ, 0<W → ∀ z∈bulk δ, ∀ i : Site W ℓ,
      (∫⁻ A, ENNReal.ofReal (Real.log ‖pinnedRowResidual A z i‖) ∂openMatrixLaw W ℓ)≤
        ENNReal.ofReal (K*Real.log (2*((W*ℓ:ℕ):ℝ))) := by
  obtain ⟨p,hp,C,hC,hMom⟩ := exists_openPinnedRowResidual_fractionalMoment hδ hδ'
  let K := ((42:ℝ)+(Real.log C+1)/Real.log 2)/p
  have hK : 0<K := div_pos (by positivity [Real.log_nonneg hC, Real.log_pos (by norm_num : (1:ℝ)<2)]) hp
  refine ⟨K,hK,?_⟩
  intro W ℓ hW z hz i
  have hM : (1:ℝ)≤((W*ℓ:ℕ):ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW (Nat.zero_lt_of_lt i.1.isLt))
  exact lintegral_positiveLog_le_of_polynomialMoment (openMatrixLaw W ℓ)
    (measurable_pinnedRowResidual z i).norm (fun _ ↦ norm_nonneg _) hp hC hM 42 (hMom W ℓ hW z hz i)

end NHBandPoisson
