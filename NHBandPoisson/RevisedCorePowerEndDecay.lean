module

public import NHBandPoisson.RevisedCorePowerRegularity
public import NHBandPoisson.RevisedCoreTailDecay

/-! The end comparison retains an arbitrary power of the bandwidth.
The only loss in the exponent comes from using the ordinary path
estimate on the neighboring blocks and the two Markov thresholds. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def revisedCorePowerTolerance (W r K : ℕ) (d : ℝ) :=
  Real.exp (-d * (r:ℝ) / W) + 1 / (W:ℝ)^K

theorem revisedCorePowerTolerance_pos (W r K : ℕ) (d : ℝ) :
    0 < revisedCorePowerTolerance W r K d := by
  unfold revisedCorePowerTolerance
  positivity

theorem revisedCorePowerTolerance_cube (W r K : ℕ) (d : ℝ) :
    1/(W:ℝ)^(K*3) ≤ revisedCorePowerTolerance W r K d ^ 3 := by
  rw [pow_mul,← one_pow 3 (M:=ℝ),← div_pow]
  exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (Real.exp_pos _).le) _

theorem revisedCorePowerTolerance_exp {W r : ℕ} (hW : 0 < W) (hr : 2 ≤ r) {d : ℝ}
    (hd : 0 < d) (K : ℕ) :
    Real.exp (-(d/W)*((r-1:ℕ):ℝ)) ≤ revisedCorePowerTolerance W r K (d/12) ^ 6 := by
  unfold revisedCorePowerTolerance
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
    (le_add_of_nonneg_right (by positivity)) _)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hl : (r:ℝ) ≤ 2*((r-1:ℕ):ℝ) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
  field_simp
  norm_num
  linarith

def RevisedCorePowerEndDecay : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ B ≥ 0, ∀ K : ℕ, ∃ M : ℕ,
    ∀ W n r : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ hn : 2 ≤ n, 2 ≤ r →
    ∀ w ∈ bulk δ, ∀ k : Fin n, r ≤ k.val → k.val+r < n → ∀ b : Fin 2,
      RevisedCoreTail (openMatrixLaw W n) W (revisedCoreEndMap hn k w b)
        (revisedCorePowerTolerance W r K d) B

theorem revisedCore_power_end_decay (ho : RevisedCorePowerOpen) : RevisedCorePowerEndDecay := by
  intro δ hδ hδ'
  obtain ⟨C,hC,d,hd,M,hM⟩ := poisson_path_ratios.1 δ hδ hδ'
  obtain ⟨c,⟨hc,hc'⟩,hL⟩ := ho δ hδ hδ'
  obtain ⟨N,hN,hp⟩ := revisedCore_choose_price
  have hD := revisedCoreLoss_pos hN hc
  let A := 3*C*1048576/revisedCoreLoss N c
  have hA : 0 < A := by unfold A; positivity
  refine ⟨d/12,by positivity,4096*(A+1),by positivity,?_⟩
  intro K
  obtain ⟨L,hL⟩ := hL (K*3)
  refine ⟨max 4 (max M L),?_⟩
  intro W n r hw hW hn hn' h₂ hr w hw' k hk hk' b
  let ε := revisedCorePowerTolerance W r K (d/12)
  have he : 0 < ε := revisedCorePowerTolerance_pos _ _ _ _
  have hw₀ : ‖w‖^2 ≤ 1 := le_trans hw' (sub_le_self _ hδ.le)
  have hu := hL W n (by omega) hW hn hn' w hw'
  have hv := hM W n (by omega) hW hn hn' w hw'
  refine ⟨measurable_revisedCoreEndMap W h₂ k w b,?_⟩
  rw [mul_assoc (4096:ℝ),add_mul,one_mul]
  refine revisedCore_large_end_bound (by omega) h₂ hw₀ hN hp hc hc' (by positivity)
    k b (by positivity) (by positivity) ?_ ?_
  · exact fun i a ↦ (hu i a).trans (ENNReal.ofReal_le_ofReal
      (revisedCorePowerTolerance_cube _ _ _ _))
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
      (mul_le_mul_of_nonneg_left (le_trans ?_ (revisedCorePowerTolerance_exp hW hr hd K)) hC.le))
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hl) (neg_nonpos.mpr (by positivity))

end NHBandPoisson
