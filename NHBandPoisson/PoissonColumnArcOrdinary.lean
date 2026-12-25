module

public import NHBandPoisson.PoissonColumnArcPropagation
public import NHBandPoisson.PoissonColumnSharp

/-! Section 6.2, after (6.9). The two normalized window masses on an
ordinary path have a small first moment when both centers are far from
the source. The windows may overlap and may meet the physical ends. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

/-- The factor α = 2(1−q)/3 is at most 2/3. Thus every rate below
3/16 in units of r/W follows from the rate 1/8 in units of r/(Wα). -/
theorem poisson_arc_open_pair_sharp {δ d : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hd : 0 < d) (hd' : d < 3/16) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → L ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W L, ∀ a b : Fin L, ∀ r : ℕ,
      r ≤ openBlockDistance i.1 a → r ≤ openBlockDistance i.1 b →
      let F X := poissonArcMass OpenAdjacent i a w X + poissonArcMass OpenAdjacent i b w X
      Integrable F (openMatrixLaw W L) ∧
      (∫ X, F X ∂openMatrixLaw W L) ≤ C * Real.exp (-d*(r:ℝ)/W) := by
  let ε := 1/8 - 2*d/3
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨C,hC,h⟩ := poisson_section_4_1_column_sharp hδ hδ' hε
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw L hL hL' w hz i a b r ha hb
  let μ := openMatrixLaw W L
  let s := probeRatioScale W (‖w‖^2)
  have hw₀ : 0 < (W:ℝ) := by positivity
  have hs : 0 < s := (probeRatioScale_bounds hw₀ hδ
    (show ‖w‖^2 ∈ Icc (0:ℝ) (1-δ) from ⟨sq_nonneg _,hz⟩)).1
  have hs' : s ≤ (W:ℝ)*(2/3) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖w‖]) hw₀.le
  have hM (k : Fin L) (hk : r ≤ openBlockDistance i.1 k) :
      Integrable (poissonArcMass OpenAdjacent i k w) μ ∧
      (∫ X, poissonArcMass OpenAdjacent i k w X ∂μ) ≤ C * Real.exp (-d*(r:ℝ)/W) := by
    obtain ⟨_,hi,_,hu⟩ := hW L hL hL' w hz i k
    have hscale : (r:ℝ)/W ≤ (2/3)*(openBlockDistance i.1 k:ℝ)/s := by
      rw [div_le_div_iff₀ hw₀ hs]
      calc
        _ ≤ (openBlockDistance i.1 k:ℝ)*((W:ℝ)*(2/3)) :=
          mul_le_mul (Nat.cast_le.mpr hk) hs' hs.le (Nat.cast_nonneg _)
        _ = _ := by ring
    have he : -(1/8-ε)*poissonColumnTime i k w ≤ -d*(r:ℝ)/W := by
      change -(1/8-ε)*((openBlockDistance i.1 k:ℝ)/s) ≤ _
      unfold ε
      convert mul_le_mul_of_nonpos_left hscale (neg_nonpos.mpr hd.le) using 1 <;> ring
    refine ⟨hi.div_const _,?_⟩
    unfold poissonArcMass
    rw [integral_div,div_le_iff₀ (show 0 < Real.sqrt (W:ℝ) by positivity)]
    refine hu.trans ?_
    rw [mul_right_comm C (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
  obtain ⟨hai,hau⟩ := hM a ha
  obtain ⟨hbi,hbu⟩ := hM b hb
  exact ⟨hai.add hbi,(integral_add hai hbi).trans_le
    ((add_le_add hau hbu).trans_eq (by ring))⟩

theorem poisson_arc_open_pair {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ d > 0, ∀ᶠ W : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → L ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W L, ∀ a b : Fin L, ∀ r : ℕ,
      r ≤ openBlockDistance i.1 a → r ≤ openBlockDistance i.1 b →
      let F X := poissonArcMass OpenAdjacent i a w X + poissonArcMass OpenAdjacent i b w X
      Integrable F (openMatrixLaw W L) ∧
      (∫ X, F X ∂openMatrixLaw W L) ≤ C * Real.exp (-d*(r:ℝ)/W) := by
  obtain ⟨C,hC,h⟩ := poisson_arc_open_pair_sharp hδ hδ' (by norm_num : (0:ℝ)<1/8) (by norm_num)
  exact ⟨C,hC,1/8,by norm_num,h⟩

end NHBandPoisson
