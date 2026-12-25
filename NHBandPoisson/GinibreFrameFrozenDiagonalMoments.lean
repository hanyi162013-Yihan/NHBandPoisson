module

public import NHBandPoisson.GinibreFrameBulkParameters
public import NHBandPoisson.GinibreFrameDiagonalPathMoments
public import NHBandPoisson.UniformPowerIntegralBounds

/-! The normalized diagonal paths are functions of the frozen sample.
Their maximum has all fixed linear exponential moments. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

open GinibreFrameBulkParameters

variable {δ : ℝ} {k : ℕ}

def ginibreFrameFrozenDiagonalPathSize (p : GinibreFrameBulkParameters δ) (x : FrozenSamples k p) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (k+1))).Nonempty)
    (fun i ↦ ‖ringIncrementPathReadout (p.sitesMinusOne+1)
      (Real.sqrt (p.width/((p.sitesMinusOne+1:ℕ):ℝ))) (x (.inl i))‖)

theorem ginibreFrameFrozenDiagonalPathSize_nonneg
    (p : GinibreFrameBulkParameters δ) (x : FrozenSamples k p) :
    0≤ginibreFrameFrozenDiagonalPathSize p x := by
  let f (i : Fin (k+1)) := ‖ringIncrementPathReadout (p.sitesMinusOne+1)
    (Real.sqrt (p.width/((p.sitesMinusOne+1:ℕ):ℝ))) (x (.inl i))‖
  exact (norm_nonneg _).trans (Finset.le_sup' f (Finset.mem_univ (0:Fin (k+1))))

theorem measurable_ginibreFrameFrozenDiagonalPathSize (p : GinibreFrameBulkParameters δ) :
    Measurable (ginibreFrameFrozenDiagonalPathSize (k:=k) p) := by
  let f (i : Fin (k+1)) (x : FrozenSamples k p) :=
    ‖ringIncrementPathReadout (p.sitesMinusOne+1)
      (Real.sqrt (p.width/((p.sitesMinusOne+1:ℕ):ℝ))) (x (.inl i))‖
  have hf (i : Fin (k+1)) : Measurable (f i) :=
    ((continuous_ringIncrementPathReadout _ _).comp (continuous_apply (Sum.inl i))).norm.measurable
  have h := Finset.measurable_sup' (f:=f) Finset.univ_nonempty (fun i _ ↦ hf i)
  convert h using 1
  funext x
  exact (Finset.sup'_apply (s:=Finset.univ) Finset.univ_nonempty f x).symm

theorem ginibreFrameFrozenDiagonalPathSize_split (p : GinibreFrameBulkParameters δ)
    (x : TangentSamples (k+1) p) :
    ginibreFrameFrozenDiagonalPathSize p (ginibreTangentRowSplit k p.sitesMinusOne x).1 =
      ginibreFrameDiagonalPathSize p.width x := by
  unfold ginibreFrameFrozenDiagonalPathSize ginibreFrameDiagonalPathSize
  congr 1

set_option maxHeartbeats 4000000 in
theorem exists_lintegral_exp_ginibreFrameFrozenDiagonalPathSize_le
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {t : ℝ} (ht : 0<t) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ p : GinibreFrameBulkParameters δ,
      (∫⁻ x, ENNReal.ofReal (Real.exp (t*ginibreFrameFrozenDiagonalPathSize p x)) ∂p.frozenLaw k)≤C := by
  obtain ⟨C,hC,hExp⟩ := exists_integral_exp_ginibreFrameDiagonalPathSize_le hδ hδ' ht k
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,?_⟩
  intro p
  let G (x : FrozenSamples k p) := ENNReal.ofReal (Real.exp (t*ginibreFrameFrozenDiagonalPathSize p x))
  have hG : Measurable G := (Real.continuous_exp.measurable.comp
    ((measurable_ginibreFrameFrozenDiagonalPathSize p).const_mul t)).ennreal_ofReal
  have h := (p.measurePreserving_frozen k).lintegral_comp hG
  change (∫⁻ x, G x ∂p.frozenLaw k)≤_
  rw [← h]
  have hEq (x : TangentSamples (k+1) p) :
    G ((ginibreTangentRowSplit k p.sitesMinusOne x).1) =
      ENNReal.ofReal (Real.exp (t*ginibreFrameDiagonalPathSize p.width x)) := by
    unfold G
    rw [ginibreFrameFrozenDiagonalPathSize_split]
  simp_rw [hEq]
  obtain ⟨hI,hB⟩ := hExp p.mark_nonneg p.mark_bulk p.width_pos p.sitesMinusOne
  unfold tangentLaw
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hB

theorem uniformPowerIntegralBounds_ginibreFrameFrozenDiagonalPathSize
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    UniformPowerIntegralBounds (frozenLaw k) (ginibreFrameFrozenDiagonalPathSize (δ:=δ) (k:=k)) := by
  refine ⟨measurable_ginibreFrameFrozenDiagonalPathSize,fun m ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := exists_lintegral_exp_ginibreFrameFrozenDiagonalPathSize_le hδ hδ' k
    (t:=1) (by norm_num)
  refine ⟨ENNReal.ofReal (m.factorial:ℝ)*C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro p
  let G := ginibreFrameFrozenDiagonalPathSize (k:=k) p
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (m.factorial:ℝ)*ENNReal.ofReal (Real.exp (1*G x)) ∂p.frozenLaw k := by
      apply lintegral_mono
      intro x
      have h₀ := ginibreFrameFrozenDiagonalPathSize_nonneg p x
      change ENNReal.ofReal (|G x|^m)≤ENNReal.ofReal (m.factorial:ℝ)*ENNReal.ofReal (Real.exp (1*G x))
      rw [abs_of_nonneg h₀,← ENNReal.ofReal_mul (by positivity),one_mul]
      apply ENNReal.ofReal_le_ofReal
      have hp := Real.pow_div_factorial_le_exp (G x) h₀ m
      have hFac : 0<(m.factorial:ℝ) := by positivity
      rw [div_le_iff₀ hFac] at hp
      exact hp.trans_eq (mul_comm _ _)
    _ ≤ _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right (h p) _

theorem uniformPowerIntegralBounds_exp_ginibreFrameFrozenDiagonalPathSize
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {t : ℝ} (ht : 0≤t) :
    UniformPowerIntegralBounds (frozenLaw k)
      (fun (p : GinibreFrameBulkParameters δ) x ↦ Real.exp (t*ginibreFrameFrozenDiagonalPathSize p x)) := by
  refine ⟨fun p ↦ Real.continuous_exp.measurable.comp
    ((measurable_ginibreFrameFrozenDiagonalPathSize p).const_mul t),fun m ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := exists_lintegral_exp_ginibreFrameFrozenDiagonalPathSize_le hδ hδ' k
    (t:=1+(m:ℝ)*t) (by positivity)
  refine ⟨C,hC,fun p ↦ (lintegral_mono fun x ↦ ?_).trans (h p)⟩
  change ENNReal.ofReal (|Real.exp (t*ginibreFrameFrozenDiagonalPathSize p x)|^m)≤_
  rw [abs_of_nonneg (Real.exp_nonneg _),← Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith only [ginibreFrameFrozenDiagonalPathSize_nonneg p x]

end NHBandPoisson
