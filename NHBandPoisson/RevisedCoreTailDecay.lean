module

public import NHBandPoisson.RevisedCoreAbsorb
public import NHBandPoisson.PoissonDirectionOpen
public import NHBandPoisson.PoissonPrefactorBound

/-! An unconditional form of interval evaluation at the probability
scale used in Step 3. Use the open-path ratio estimate at the target
and regularity of the shifted column at the opposite physical end. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n r : ℕ} {w : ℂ} {s c d : ℝ}

def RevisedCoreTail {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ) (A : Ω → Matrix I J ℂ) (ε B : ℝ) : Prop :=
  Measurable A ∧ μ {X | ε^3 ≤ revisedCoreHS W (A X)} ≤ ENNReal.ofReal (B*ε^3)

def RevisedCoreEndTailDecay : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ B ≥ 0, ∃ M : ℕ,
    ∀ W n r : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ hn : 2 ≤ n, 2 ≤ r →
    ∀ w ∈ bulk δ, ∀ k : Fin n, r ≤ k.val → k.val+r < n → ∀ b : Fin 2,
      RevisedCoreTail (openMatrixLaw W n) W (revisedCoreEndMap hn k w b)
        (revisedCoreTolerance W r d) B

theorem revisedCore_ordinary_level (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n)
    (hs : 0 < s) (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ revisedCoreBlocks k, (∫⁻ X, ENNReal.ofReal
      (probeMassRatio i a (pinnedRowCandidate X w i)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C*s^6)) :
    openMatrixLaw W n {X | shiftedBandMatrix X w ∈ revisedCoreEndEvent i k
        (d*(d*revisedCoreRatioLevel (s^3)))} ≤ ENNReal.ofReal ((3*C*1048576/d)*s^3) := by
  have ht : 0 < d*(d*revisedCoreRatioLevel (s^3)) := by unfold revisedCoreRatioLevel; positivity
  refine (revisedCore_ordinary_test hW w i k ht (by positivity) h).trans_eq ?_
  rw [show d*(d*revisedCoreRatioLevel (s^3)) = (d*(s^3/1048576))^2 by
    unfold revisedCoreRatioLevel; ring,Real.sqrt_sq (by positivity)]
  congr 1
  field_simp

theorem revisedCore_end_tail_decay : RevisedCoreEndTailDecay := by
  intro δ hδ hδ'
  obtain ⟨C,hC,d,hd,M,hM⟩ := poisson_path_ratios.1 δ hδ hδ'
  obtain ⟨c,⟨hc,hc'⟩,B,hB,L,hL⟩ := direction_open_regularity δ hδ hδ'
  obtain ⟨N,hN,hp⟩ := revisedCore_choose_price
  have hD := revisedCoreLoss_pos hN hc
  let A := 3*C*1048576/revisedCoreLoss N c
  have hA : 0 < A := by unfold A; positivity
  refine ⟨d/12,by positivity,4096*(A+B),by positivity,max 4 (max M L),?_⟩
  intro W n r hw hW hn hn' h₂ hr w hw' k hk hk' b
  let ε := revisedCoreTolerance W r (d/12)
  have he : 0 < ε := revisedCoreTolerance_pos _ _ _
  have hw₀ : ‖w‖^2 ≤ 1 := le_trans hw' (sub_le_self _ hδ.le)
  have hu := hL W n (by omega) hW hn hn' w hw'
  have hv := hM W n (by omega) hW hn hn' w hw'
  refine ⟨measurable_revisedCoreEndMap W h₂ k w b,?_⟩
  rw [mul_assoc (4096:ℝ),add_mul]
  refine revisedCore_large_end_bound (by omega) h₂ hw₀ hN hp hc hc' (by positivity)
    k b (by positivity) (by positivity) ?_ ?_
  · intro i a
    refine (hu i a).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₀ : 1/(W:ℝ) ≤ ε := (revisedCoreTolerance_bounds W r hW
      (show 0 < d/12 by positivity)).1
    have h₁ : (1:ℝ) ≤ W := by exact_mod_cast hW
    calc
      _ ≤ B/(W:ℝ)^3 := div_le_div_of_nonneg_left hB (by positivity)
        (pow_le_pow_right₀ h₁ (by norm_num))
      _ = B*(1/(W:ℝ))^3 := by ring
      _ ≤ B*ε^3 := by gcongr
  · intro i hi
    refine revisedCore_ordinary_level hW w i k he hD hC.le ?_
    intro a ha
    have hl : r-1 ≤ openBlockDistance i.1 a := by
      have ha' := (Finset.mem_filter.mp ha).2
      unfold OpenAdjacent at ha'
      unfold openBlockDistance
      unfold revisedCoreEnd at hi
      omega
    refine (hv i a).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_trans ?_ (revisedCore_end_exp hW hr hd)) hC.le))
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hl) (neg_nonpos.mpr (by positivity))

end NHBandPoisson
