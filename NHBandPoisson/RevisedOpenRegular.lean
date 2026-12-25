module

public import NHBandPoisson.RevisedOpenFirst

/-! All switch and determinant hypotheses of the integrated comparison
follow from ordinary share and forced-count deviations. -/

@[expose] public noncomputable section

open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n W M : ℕ} {A : Finset (Fin (n+1))} {R τ : Fin (n+1) → ℝ}
  {δ : ℝ} {f : Fiber n}

/-- Compatibility of the discrete smoothing length with active thresholds. -/
structure Widths (W M : ℕ) (δ : ℝ) (A : Finset (Fin (n+1))) (τ R : Fin (n+1) → ℝ) :
    Prop where
  length : (2:ℝ) ≤ M
  square : (M:ℝ)^2 ≤ W*δ
  minimum : 8 ≤ W*δ
  cell : ∀ i ∈ A, outer M R i ≤ τ i * W
  floor : ∀ i ∈ A, 2/(M:ℝ) ≤ τ i

theorem Widths.pos (h : Widths W M δ A τ R) : 0 < M := by
  exact_mod_cast (by linarith [h.length] : (0:ℝ) < M)

theorem Widths.scale (h : Widths W M δ A τ R) (e : Fin n) :
    2/(M:ℝ) ≤ edgeScale A τ e := by
  unfold edgeScale
  split
  · next hi => exact (h.floor _ hi.1).trans (le_max_left _ _)
  · exact (div_le_one (by exact_mod_cast h.pos : (0:ℝ) < M)).mpr h.length

theorem Widths.lower (h : Widths f.W M δ A τ R) (hδ : 0 < δ) (hb : δ ≤ 1-f.q)
    (ht : Typical f A δ τ) (i : Fin (n+1)) (hi : i ∈ A) :
    f.W * δ/4 ≤ f.m - outer M R i := by
  have hw : (0:ℝ) ≤ f.W := Nat.cast_nonneg _
  unfold Fiber.m
  linarith only [mul_le_mul_of_nonneg_left hb hw,
    mul_le_mul_of_nonneg_right (ht i hi).1 hw, h.cell _ hi, mul_nonneg hw hδ.le]

theorem Widths.large (h : Widths f.W M δ A τ R) (hδ : 0 < δ) (hb : δ ≤ 1-f.q)
    (ht : Typical f A δ τ) (i : Fin (n+1)) (hi : i ∈ A) :
    2 ≤ f.m - outer M R i := by
  exact (show (2:ℝ) ≤ f.W * δ/4 by linarith [h.minimum]).trans (h.lower hδ hb ht i hi)

theorem Widths.correction (h : Widths W M δ A τ R) (e g : Fin n) {x : ℝ}
    (hx : W*δ/4 ≤ x) : 1 ≤ edgeScale A τ e * edgeScale A τ g * x := by
  have hp : (0:ℝ) < M := by exact_mod_cast h.pos
  have hx' : 0 ≤ x := by linarith [h.minimum]
  have hleft : 0 ≤ edgeScale A τ e := (by positivity : (0:ℝ) ≤ 2/M).trans (h.scale e)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul (h.scale e) (h.scale g) (by positivity) hleft) hx')
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [h.square]

theorem concrete_switches (h : Widths f.W M δ A τ R)
    (hd : RowData f) (hW : 0 < f.W) (hδ : 0 < δ)
    (hq : 0 ≤ f.q) (hb : δ ≤ 1-f.q) (ht : Typical f A δ τ) :
    SwitchBounds OpenAdjacent (ends A) (signedWeight A f.μ f.b) (markWeight A f.S)
      (cutoff OpenAdjacent M f.m R) (sharp OpenAdjacent f.m (outer M R)) (100/δ^2)
      (edgeScale A τ) := by
  refine ⟨ends_supported A,mark_nonneg A (fun i ↦ (hd.S_pos i).le),sharp_nonneg _ _ _,
    fun i ↦ (by positivity : (0:ℝ) ≤ 2/M).trans (h.scale i), ?_⟩
  intro e g he hg B hB
  have he' := chosen_active e he
  have hg' := chosen_active g hg
  have hc (j : Fin n) (i) :
      |(ends A j).count B i - f.m| ≤ outer M R (ends A j).col :=
    cutoff_augmented h.pos hB _ _ (ends_supported A j i)
  have hl (j : Fin n) (hj : (ends A j).col ∈ A) (i) :
      f.W * δ / 4 ≤ (ends A j).count B i :=
    (h.lower hδ hb ht _ hj).trans (by linarith [(abs_le.mp (hc j i)).1])
  have hf (j : Fin n) (hj : (ends A j).col ∈ A) :=
    path_first hd hW hδ hq hb ht j B
      (fun i ↦ (show (2:ℝ) ≤ f.W * δ / 4 by linarith [h.minimum]).trans (hl j hj i))
      (fun i ↦ (hc j i).trans (h.cell _ hj))
  exact ⟨hf e he', hf g hg', cutoff_bounds h.pos (ends_supported A e) (ends_supported A g)
    (h.scale e) (h.scale g) (h.large hδ hb ht _ he') (h.large hδ hb ht _ hg') hB,
    fun i _ ↦ h.correction e g (hl e he' i)⟩

def windowFamily (W M : ℕ) (R : Fin (n+1) → ℝ) (q : ℝ) :=
  cutoff OpenAdjacent M (W*(1-q)/3) R

def sample (W M : ℕ) (R : Fin (n+1) → ℝ) :=
  physical W (windowFamily W M R) (outer M R)

theorem sample_regular {ω : Position n} (h : Widths W M δ A τ R) (hW : 0 < W)
    (hδ : 0 < δ) (hμ : ∀ i, 0 < ω.2.1 i) (hb : δ ≤ 1-‖ω.1‖^2)
    (ht : Typical (sample W M R ω) A δ τ) :
    (sample W M R ω).Regular A δ (100/δ^2) τ (edgeScale A τ) := by
  let f := sample W M R ω
  have hd : RowData f := physical_rows hμ
  have hp (i : Fin (n+1)) (j : Fin 3) :
      0 ≤ openPathMaskedShare (openPathMassLogIncrements ω.2.1) i j :=
    maskedLocalShare_nonneg _ _ _ _
  refine ⟨fun B ↦ (cutoff_unit h.pos B).1, fun i ↦ (hd.S_pos i).le, sq_nonneg _, hb,
    fun i ↦ ⟨hp i 0,hp i 2,?_⟩,fun i ↦ hp i 1,ht,?_⟩
  · have he := sum_openPathMaskedShare (openPathMassLogIncrements ω.2.1) i
    rw [Fin.sum_univ_three] at he
    exact (show openPathMaskedShare (openPathMassLogIncrements ω.2.1) i 0 +
      openPathMaskedShare (openPathMassLogIncrements ω.2.1) i 2 ≤ 1 by linarith [hp i 1])
  · exact concrete_switches h hd hW hδ (sq_nonneg _) hb ht

end NHBandPoisson.RevisedOpen
