module

public import NHBandPoisson.PinnedRatioMoments

/-! A minor Green function bound gives the fractional moment of a pinned
right vector by summing over its incident column. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lintegral_pinnedRowCandidate_le_of_minorDecay (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hR : ∀ ⦃u v⦄, R u v → R v u) (hW : 0<W) (z : ℂ) (a x : Site W ℓ)
    (d : Fin ℓ → Fin ℓ → ℕ) (hSelf : d a.1 a.1=0)
    (hTriangle : ∀ i j k, d i k ≤ d i j + d j k)
    (hNeighbor : ∀ u, R a.1 u → d u a.1 ≤ 1)
    (hCard : (minorBlockNeighbors R a.1).card≤2)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hc : 0<c)
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j=0)
    (hMinor : ∀ u v : DeletedSite a,
      (∫⁻ A, scalarSquarePower q ((principalMinor (shiftedBandMatrix A z) a)⁻¹ u v)
        ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      ENNReal.ofReal (C*(W:ℝ)^38*Real.exp (-c*d u.val.1 v.val.1/W))) :
    (∫⁻ A, scalarSquarePower (q/2) (pinnedRowCandidate A z a x)
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      ENNReal.ofReal ((6*max 1 C*Real.exp (c/2))*(W:ℝ)^40*Real.exp (-(c/2)*d x.1 a.1/W)) := by
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_assembleSupportedBox P).measurable.aemeasurable).mpr inferInstance
  let B := max 1 C
  have hB : 1≤B := le_max_left ..
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hPow : 1≤B*(W:ℝ)^38 := by
    simpa only [one_mul] using mul_le_mul hB (one_le_pow₀ hw : 1≤(W:ℝ)^38) zero_le_one hB₀
  by_cases hx : x=a
  · subst x
    change (∫⁻ A, scalarSquarePower (q/2) (pinnedRowCandidate A z a a) ∂μ) ≤ _
    simp only [pinnedRowCandidate_at_pin,hSelf,Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one]
    have hOne : scalarSquarePower (q/2) 1 = 1 := by simp [scalarSquarePower]
    rw [hOne,lintegral_const,measure_univ,mul_one,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hE : 1≤Real.exp (c/2) := Real.one_le_exp_iff.mpr (by positivity)
    have hN : 1≤6*B := by linarith
    simpa only [one_mul] using mul_le_mul (mul_le_mul hN hE zero_le_one (by positivity))
      (one_le_pow₀ hw : 1≤(W:ℝ)^40) zero_le_one (by positivity)
  · let p := q/2
    have hp : 0<p := by dsimp [p]; positivity
    have hp' : p≤1/2 := by dsimp [p]; linarith
    let x' : DeletedSite a := ⟨x,hx⟩
    let s := activeMinorSites R a
    let H (A : BandMatrix W ℓ) := (principalMinor (shiftedBandMatrix A z) a)⁻¹
    let F (y : DeletedSite a) (r : ℝ) (A : BandMatrix W ℓ) := scalarSquarePower r (H A x' y)
    let G (y : DeletedSite a) (r : ℝ) (A : BandMatrix W ℓ) := scalarSquarePower r (A y.val a)
    let z₀ := Real.exp (-(c/2)*d x.1 a.1/W)
    let M := (2*B*Real.exp (c/2))*(W:ℝ)^39*z₀
    have hM : 0≤M := by unfold M z₀; positivity
    let e : DeletedSite a ↪ Site W ℓ := Function.Embedding.subtype _
    have hH : Measurable H := measurable_complexMatrixInverse.comp
      ((continuous_id.matrix_submatrix e e).measurable.comp (continuous_shiftedBandMatrix z).measurable)
    have hF (y : DeletedSite a) (r : ℝ) : Measurable (F y r) :=
      (measurable_scalarSquarePower r).comp (hH.eval_matrix (i := x') (j := y))
    have hG (y : DeletedSite a) (r : ℝ) : Measurable (G y r) :=
      (measurable_scalarSquarePower r).comp (measurable_id.eval_matrix (i := y.val) (j := a))
    have hTerm (y : DeletedSite a) (hy : y∈s) : (∫⁻ A, F y p A * G y p A ∂μ) ≤ ENNReal.ofReal M := by
      have hyR : R a.1 y.val.1 := (Finset.mem_filter.mp hy).2
      have h1 : (∫⁻ A, F y q A ∂μ) ≤ ENNReal.ofReal (B*(W:ℝ)^38*Real.exp (-c*d x.1 y.val.1/W)) :=
        (hMinor x' y).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
            (by positivity)) (Real.exp_nonneg _)))
      have hHq : (∫⁻ A, F y q A ∂μ)^(1/2 : ℝ) ≤
          ENNReal.ofReal (B*(W:ℝ)^38*Real.exp (-(c/2)*d x.1 y.val.1/W)) := by
        refine (ENNReal.rpow_le_rpow h1 (by norm_num : (0:ℝ)≤1/2)).trans ?_
        have he : (-c*(d x.1 y.val.1 : ℝ)/W)/2= -(c/2)*d x.1 y.val.1/W := by ring
        simpa only [he] using ofReal_expEnvelope_root_le _ (-c*(d x.1 y.val.1 : ℝ)/W) hPow
      have hGq : (∫⁻ A, G y q A ∂μ)^(1/2 : ℝ) ≤ ENNReal.ofReal (2*(W:ℝ)) := by
        have hb := lintegral_supportedBoxEntry_squarePower_le P hW y.val a (fun _ _ ↦ hR hyR)
          hq.le (hq'.trans (by norm_num))
        refine (ENNReal.rpow_le_rpow hb (by norm_num : (0:ℝ)≤1/2)).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ)≤1/2)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
      have hd : d x.1 a.1≤d x.1 y.val.1+1 :=
        (hTriangle x.1 y.val.1 a.1).trans (add_le_add le_rfl (hNeighbor y.val.1 hyR))
      have hExp := exp_decay_le_of_distance_le_add_one hW (by positivity : 0≤c/2) hd
      calc
        _ = ∫⁻ A, (F y q A)^(1/2 : ℝ)*(G y q A)^(1/2 : ℝ) ∂μ := by
          apply lintegral_congr
          intro A
          simp only [F,G,scalarSquarePower_root,p]
        _ ≤ (∫⁻ A, F y q A ∂μ)^(1/2 : ℝ)*(∫⁻ A, G y q A ∂μ)^(1/2 : ℝ) :=
          ENNReal.lintegral_mul_norm_pow_le (hF y q).aemeasurable (hG y q).aemeasurable
            (by norm_num) (by norm_num) (by norm_num)
        _ ≤ ENNReal.ofReal (B*(W:ℝ)^38*Real.exp (-(c/2)*d x.1 y.val.1/W)) *
              ENNReal.ofReal (2*(W:ℝ)) := mul_le_mul' hHq hGq
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ (B*(W:ℝ)^38*(Real.exp (c/2)*z₀))*(2*(W:ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity)
            _ = M := by unfold M; ring
    calc
      _ ≤ ∫⁻ A, ∑ y ∈ s, F y p A*G y p A ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hSupp] with A hA
        rw [pinnedRowCandidate_apply_eq_sum A z a x',scalarSquarePower_neg]
        have hSum : (∑ y : DeletedSite a, H A x' y * A y.val a) =
            ∑ y ∈ s, H A x' y * A y.val a := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro y _ hy
          have hn : ¬R y.val.1 a.1 := fun hr ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR hr⟩)
          rw [hA y.val a hn,mul_zero]
        rw [hSum]
        simpa only [F,G,scalarSquarePower_mul] using
          scalarSquarePower_finset_sum_le hp hp' s (fun y ↦ H A x' y*A y.val a)
      _ = ∑ y ∈ s, ∫⁻ A, F y p A*G y p A ∂μ :=
        lintegral_finsetSum s (fun y _ ↦ (hF y p).mul (hG y p))
      _ ≤ ∑ _y ∈ s, ENNReal.ofReal M := Finset.sum_le_sum hTerm
      _ = (s.card : ℝ≥0∞)*ENNReal.ofReal M := by simp
      _ ≤ ENNReal.ofReal (3*(W:ℝ))*ENNReal.ofReal M := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
        exact mul_le_mul_left (by exact_mod_cast card_activeMinorSites_le R a hCard) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold M z₀
        ring

end NHBandPoisson
