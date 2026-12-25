module

public import NHBandPoisson.ExpandedFarColumnEntry

/-! Summing the near-source entries of the resolvent column. The
dimension cost comes only from the three observed blocks. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W L n s r : ℕ}

theorem expandedFarColumn_window_le (hW : 1 ≤ W) (i : Site W n) (v : BandVector W n) :
    ‖revisedCoreWindow i.1 v‖ / Real.sqrt W ≤
      ∑ x : RevisedCoreIndex W i.1, ‖v x.val‖ := by
  have h : 1 ≤ Real.sqrt W := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ W by exact_mod_cast hW)
  refine (div_le_self (norm_nonneg _) h).trans ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    EuclideanSpace.norm_sq_eq,sq (∑ x : RevisedCoreIndex W i.1, ‖v x.val‖),Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun y : RevisedCoreIndex W i.1 ↦ ‖v y.val‖) (fun _ _ ↦ norm_nonneg _) hx)
      (norm_nonneg _)

theorem expandedFarColumn_window_card (hW : 1 ≤ W) (i : Site W n) :
    (Fintype.card (RevisedCoreIndex W i.1) : ℝ) ≤ 4 * W := by
  have h := card_boxRowColumns_le_of_neighbors OpenAdjacent i (card_open_minorBlockNeighbors_le_two _)
  change Fintype.card (RevisedCoreIndex W i.1) ≤ 3*W+1 at h
  exact_mod_cast (show Fintype.card (RevisedCoreIndex W i.1) ≤ 4*W by omega)

theorem expandedFarColumn_window
    (hW : 1 ≤ W) (hr : 1 ≤ r) (h : s+n ≤ L) (i : Site W n)
    (hi : 3*r ≤ i.1.val) (hi' : i.1.val + 3*r < n)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} {w : ℂ} (hw : w∈K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let e := boxIntervalSiteEmbedding W s h
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      ((cutPeriodicWrap X).submatrix e e)) ∂matrixLaw W L) ≤
      ENNReal.ofReal (11520*(max 1 C)^2*(W:ℝ)^40*Real.exp (-(c/9)*r/W)) := by
  intro e
  let F (x : RevisedCoreIndex W i.1) (X : BandMatrix W L) :=
    ‖boxGreenEntry w (e x.val) (e i) X -
      boxGreenEntry w x.val i ((cutPeriodicWrap X).submatrix e e)‖
  have hm (x) : Measurable (fun X ↦ ENNReal.ofReal (F x X)) :=
    ((measurable_boxGreenEntry w (e x.val) (e i)).sub ((measurable_boxGreenEntry w x.val i).comp
      ((continuous_cutPeriodicWrap W L).matrix_submatrix e e).measurable)).norm.ennreal_ofReal
  let B := 2880*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*r/W)
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∫⁻ X, ∑ x, ENNReal.ofReal (F x X) ∂matrixLaw W L := by
      apply lintegral_mono
      intro X
      dsimp only
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ show 0 ≤ F x X from norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (expandedFarColumn_window_le hW i _)
    _ = ∑ x, ∫⁻ X, ENNReal.ofReal (F x X) ∂matrixLaw W L :=
      lintegral_finsetSum _ (fun x _ ↦ hm x)
    _ ≤ ∑ _x : RevisedCoreIndex W i.1, ENNReal.ofReal B :=
      Finset.sum_le_sum fun x _ ↦ expandedFarColumn_entry hW hr h i x.val hi hi'
        x.property hq hq' hC hc hw hDecay
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hB),Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right (expandedFarColumn_window_card hW i) hB).trans_eq ?_
      unfold B
      ring

/-- Uniform first moment in the periodic coupling, with no upper
bound on the ambient or subinterval length. -/
theorem expandedFarColumn_ring_interval :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C > 0,
    ∀ W L r n s : ℕ, 1 ≤ W → 1 ≤ r → ∀ h : s+n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := boxIntervalSiteEmbedding W s h
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      ((cutPeriodicWrap X).submatrix e e)) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C*(W:ℝ)^40*Real.exp (-d*(r:ℝ)/W)) := by
  intro δ hδ hδ'
  obtain ⟨q,hq,hq',C,hC,c,hc,hDecay⟩ := exists_gaussianBoxBlockDecay_allWidths hδ hδ'.le
  refine ⟨c/9,by positivity,11520*(max 1 C)^2,by positivity,?_⟩
  intro W L r n s hW hr hs i hi hi' w hw
  exact expandedFarColumn_window hW hr hs i hi hi' hq hq' hC hc.le hw (hDecay W hW)

end NHBandPoisson
