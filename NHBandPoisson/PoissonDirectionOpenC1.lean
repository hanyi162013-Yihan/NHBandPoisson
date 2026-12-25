module

public import NHBandPoisson.PoissonDirectionOpenIncrements

/-! Appendix C.1 for a deleted row of the ordinary Gaussian band
matrix. The increment and vertex estimates hold simultaneously. The
same event can be read from the pinned kernel or the resolvent column. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

/-- The physical depth is to the path ends only. The constants θ and
c are uniform in the desired probability exponent, and the source and
all observation sites can include both endpoints. -/
theorem direction_open_C1 {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ θ∈Ioo (0:ℝ) 1, ∃ c∈Ioc (0:ℝ) 1, ∀ A : ℕ, ∃ C>0,
      ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n+1 → n+1≤W^2 →
      ∀ z∈bulk δ, ∀ i : Site W (n+1),
      openMatrixLaw W (n+1) {X |
        (∃ e : Fin n, C*(columnEta W+θ^pathBondDepth e) <
          |openKernelLogMassIncrements (pinnedRowCandidate X z i) e|) ∨
        (∃ a : Fin (n+1), 1-c < directionEnergy z (revisedCoreOpenWindow i a z X))} ≤
          ENNReal.ofReal (1/(W:ℝ)^A) := by
  obtain ⟨θ,hθ,hinc⟩ := direction_open_increment_regularity hδ hδ'
  obtain ⟨c,hc,hgap⟩ := direction_open_max_regularity hδ hδ'
  refine ⟨θ,hθ,c,hc,fun A ↦ ?_⟩
  obtain ⟨C,hC,hi⟩ := hinc ((A+1:ℕ):ℝ) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hi,hgap (A+1),eventually_ge_atTop 2] with W hi hg hw n hn hn' z hz i
  have ha := hi n hn hn' z hz i
  have hb := hg (n+1) hn hn' z hz i
  rw [Real.rpow_neg (Nat.cast_nonneg W),Real.rpow_natCast,← one_div] at ha
  refine (measure_union_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div,one_add_one_eq_two]
  apply ENNReal.ofReal_le_ofReal
  have hw' : (2:ℝ)≤W := by exact_mod_cast hw
  have hp : (0:ℝ)<W := by linarith
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hw' (by positivity)

/-- Both parts of (C.1) as inequalities on the same deleted-row
mass profile. -/
theorem direction_open_C1_pinned {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ θ∈Ioo (0:ℝ) 1, ∃ c∈Ioc (0:ℝ) 1, ∀ A : ℕ, ∃ C>0,
      ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n+1 → n+1≤W^2 →
      ∀ z∈bulk δ, ∀ i : Site W (n+1),
      openMatrixLaw W (n+1) {X |
        let y := openKernelLogMassIncrements (pinnedRowCandidate X z i)
        (∃ e : Fin n, C*(columnEta W+θ^pathBondDepth e) < |y e|) ∨
        (∃ a : Fin (n+1), openPathVertexMargin (fun _ ↦ ‖z‖^2) y a < c)} ≤
          ENNReal.ofReal (1/(W:ℝ)^A) := by
  obtain ⟨θ,hθ,c,hc,h⟩ := direction_open_C1 hδ hδ'
  refine ⟨θ,hθ,c,hc,fun A ↦ ?_⟩
  obtain ⟨C,hC,hi⟩ := h A
  refine ⟨C,hC,?_⟩
  filter_upwards [hi,eventually_gt_atTop 0] with W hi hw n hn hn' z hz i
  refine (measure_congr ?_).trans_le (hi n hn hn' z hz i)
  filter_upwards [ae_all_iff.mpr (ae_directionWindow_margin hw z i)] with X hx
  apply propext
  simp only [hx]
  apply or_congr Iff.rfl
  exact exists_congr fun _ ↦ sub_lt_comm

/-- The simultaneous estimate on the raw resolvent column. -/
theorem direction_open_C1_resolvent {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ θ∈Ioo (0:ℝ) 1, ∃ c∈Ioc (0:ℝ) 1, ∀ A : ℕ, ∃ C>0,
      ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n+1 → n+1≤W^2 →
      ∀ z∈bulk δ, ∀ i : Site W (n+1),
      openMatrixLaw W (n+1) {X |
        (∃ e : Fin n, C*(columnEta W+θ^pathBondDepth e) <
          |openKernelLogMassIncrements (revisedCoreColumn X z i) e|) ∨
        (∃ a : Fin (n+1), 1-c < directionEnergy z (revisedCoreOpenWindow i a z X))} ≤
          ENNReal.ofReal (1/(W:ℝ)^A) := by
  obtain ⟨θ,hθ,c,hc,h⟩ := direction_open_C1 hδ hδ'
  refine ⟨θ,hθ,c,hc,fun A ↦ ?_⟩
  obtain ⟨C,hC,hi⟩ := h A
  refine ⟨C,hC,?_⟩
  filter_upwards [hi,eventually_gt_atTop 0] with W hi hw n hn hn' z hz i
  refine (measure_congr ?_).trans_le (hi n hn hn' z hz i)
  filter_upwards [ae_direction_open_increments hw z i] with X hx
  simp only [hx]

end NHBandPoisson
