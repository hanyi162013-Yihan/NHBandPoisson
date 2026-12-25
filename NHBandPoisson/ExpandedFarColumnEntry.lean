module

public import NHBandPoisson.ExpandedFarColumnMoment
public import NHBandPoisson.SharedIntervalGreenComparison
public import NHBandPoisson.RevisedCorePowerComparison

/-! Coupling across the periodic cut and the interval boundaries.
The common interval omits the last block of the ordinary box so that
it is a proper subinterval even if the original box fills the ring. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W L M r n s : ℕ}

theorem expandedFarColumn_shared_interval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure (BandMatrix W L)) (ν' : Measure (BandMatrix W M))
    (A : Ω → BandMatrix W L) (B : Ω → BandMatrix W M)
    (hA : MeasurePreserving A μ ν) (hB : MeasurePreserving B μ ν')
    (e : Site W r ↪ Site W L) (e' : Site W r ↪ Site W M) (x y : Site W r) (z : ℂ)
    (hEq : ∀ᵐ ω ∂μ, (A ω).submatrix e e=(B ω).submatrix e' e')
    (C D : ℝ≥0∞)
    (h₁ : (∫⁻ X, ENNReal.ofReal ‖boxIntervalGreenDifference e z x y X‖ ∂ν)≤C)
    (h₂ : (∫⁻ X, ENNReal.ofReal ‖boxIntervalGreenDifference e' z x y X‖ ∂ν')≤D) :
    (∫⁻ ω, ENNReal.ofReal ‖boxGreenEntry z (e x) (e y) (A ω)-boxGreenEntry z (e' x) (e' y) (B ω)‖ ∂μ)≤C+D := by
  let F (X : BandMatrix W L) := ENNReal.ofReal ‖boxIntervalGreenDifference e z x y X‖
  let G (X : BandMatrix W M) := ENNReal.ofReal ‖boxIntervalGreenDifference e' z x y X‖
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference e z x y).norm
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference e' z x y).norm
  calc
    _ ≤ ∫⁻ ω, F (A ω)+G (B ω) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hEq] with ω h
      unfold F G boxIntervalGreenDifference
      rw [← h,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      rw [norm_sub_rev (boxGreenEntry z (e' x) (e' y) (B ω)) (boxGreenEntry z x y ((A ω).submatrix e e))]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = (∫⁻ X, F X ∂ν)+(∫⁻ X, G X ∂ν') := by
      have hf : Measurable (fun ω ↦ F (A ω)) := hF.comp hA.measurable
      rw [lintegral_add_left hf,hA.lintegral_comp hF,hB.lintegral_comp hG]
    _ ≤ _ := add_le_add h₁ h₂

/-- The first moment for every entry in the three-block observation
window, averaged over the original periodic law. -/
theorem expandedFarColumn_entry
    (hW : 1 ≤ W) (hr : 1 ≤ r) (h : s+n ≤ L)
    (i x : Site W n) (hi : 3*r ≤ i.1.val) (hi' : i.1.val + 3*r < n)
    (hx : OpenAdjacent i.1 x.1)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} {w : ℂ} (hw : w∈K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let e := boxIntervalSiteEmbedding W s h
    (∫⁻ X, ENNReal.ofReal ‖boxGreenEntry w (e x) (e i) X -
        boxGreenEntry w x i ((cutPeriodicWrap X).submatrix e e)‖ ∂matrixLaw W L) ≤
      ENNReal.ofReal (2880*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*r/W)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ L by omega)
  intro e
  let u := n-1
  have hu : 0+u ≤ n := by unfold u; omega
  have hu' : s+u ≤ m+3 := by omega
  have hus : u < m+3 := by unfold u; omega
  let a := boxIntervalSiteEmbedding W 0 hu
  let f := boxIntervalSiteEmbedding W s hu'
  have hxi : i.1.val ≤ x.1.val + 1 ∧ x.1.val ≤ i.1.val + 1 := by
    unfold OpenAdjacent at hx
    omega
  let x' : Site W u := (⟨x.1.val,by unfold u; omega⟩,x.2)
  let i' : Site W u := (⟨i.1.val,by unfold u; omega⟩,i.2)
  have hax : a x' = x := Prod.ext (Fin.ext (Nat.zero_add x.1.val)) rfl
  have hai : a i' = i := Prod.ext (Fin.ext (Nat.zero_add i.1.val)) rfl
  have he (y : Site W u) : e (a y) = f y := by
    refine Prod.ext (Fin.ext ?_) rfl
    change s + (0 + y.1.val) = s + y.1.val
    rw [zero_add]
  have hxi' : OpenAdjacent i'.1 x'.1 := by
    apply (openAdjacent_boxInterval_iff 0 hu _ _).mp
    change OpenAdjacent (a i').1 (a x').1
    rw [hai,hax]
    exact hx
  have hd : r ≤ blockDistanceToIntervalEnds x'.1 := by
    change r ≤ min x.1.val (u-1-x.1.val)
    unfold u
    omega
  let Q (X : BandMatrix W (m+3)) := (cutPeriodicWrap X).submatrix e e
  have hQ : MeasurePreserving Q (matrixLaw W (m+3)) (openMatrixLaw W n) :=
    (measurePreserving_openIntervalRestriction W s h).comp (measurePreserving_cutPeriodicWrap W _)
  have hEq : ∀ᵐ X ∂matrixLaw W (m+3), X.submatrix f f = (Q X).submatrix a a := by
    filter_upwards [ae_cutPeriodicWrap_intervalRestriction_eq (W := W) s hu' hus] with X hX
    change (cutPeriodicWrap X).submatrix f f = X.submatrix f f at hX
    rw [← hX]
    ext v z
    change cutPeriodicWrap X (f v) (f z) = cutPeriodicWrap X (e (a v)) (e (a z))
    rw [he,he]
  have h₁ := expandedFarColumn_ring_interval_entry hW w s hu' hus x' i' r
    hq hq' hC hc hxi' hw hDecay (fun v y hv ↦ hd.trans
      (blockDistanceToIntervalEnds_le x' v (adjacent_intervalExterior_boundary s hu' v y hv)))
  have h₂ := expandedFarColumn_open_interval hW w 0 hu x' i' r
    hq hq' hC hc hxi' hw hDecay (fun v y hv ↦ hd.trans
      (blockDistanceToIntervalEnds_le x' v (openAdjacent_intervalExterior_boundary 0 hu v y hv)))
  have hbound := expandedFarColumn_shared_interval _ _ _ id Q (MeasurePreserving.id _) hQ
    f a x' i' w hEq _ _ h₁ h₂
  rw [← he,← he,hax,hai] at hbound
  refine hbound.trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NHBandPoisson
