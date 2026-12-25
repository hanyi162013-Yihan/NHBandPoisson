module

public import NHBandPoisson.PinnedIntervalCandidateIdentity

/-! Fractional moments of the difference of right pin candidates inside
a coupled principal interval. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem lintegral_boxIntervalPinnedCandidateDifference_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hR : ∀ ⦃u v⦄, R u v → R v u)
    (hW : 0<W) (z : ℂ) (e : Site W r ↪ Site W ℓ) (a x : Site W r)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    {q B t : ℝ} (hq : 0<q) (hq' : q≤1) (hB : 1≤B)
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j=0)
    (hMinor : ∀ x' : DeletedSite a, x'.val=x → ∀ y∈activeMinorSites OpenAdjacent a,
      (∫⁻ A, scalarSquarePower q (boxIntervalMinorGreenDifference e z a x' y A)
        ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
        ENNReal.ofReal (B*Real.exp t)) :
    (∫⁻ A, scalarSquarePower (q/2) (boxIntervalPinnedCandidateDifference e z a x A)
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      ENNReal.ofReal (6*B*(W:ℝ)^2*Real.exp (t/2)) := by
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  let p := q/2
  have hp : 0<p := by dsimp [p]; positivity
  have hp' : p≤1/2 := by dsimp [p]; linarith
  by_cases hx : x=a
  · subst x
    have he : scalarSquarePower (q/2) 0=0 := by
      rw [scalarSquarePower_eq_ofReal_norm_rpow,norm_zero,Real.zero_rpow (by positivity : 2*(q/2)≠0),ENNReal.ofReal_zero]
    simp only [boxIntervalPinnedCandidateDifference_at_pin,he,lintegral_zero,zero_le]
  · let x' : DeletedSite a := ⟨x,hx⟩
    let s := activeMinorSites OpenAdjacent a
    let F (y : DeletedSite a) (A : BandMatrix W ℓ) := boxIntervalMinorGreenDifference e z a x' y A
    let G (y : DeletedSite a) (A : BandMatrix W ℓ) := A (e y.val) (e a)
    let M := ENNReal.ofReal (B*Real.exp (t/2))*ENNReal.ofReal (2*(W:ℝ))
    have hw : (1:ℝ)≤W := by exact_mod_cast hW
    have hF (y : DeletedSite a) : Measurable (F y) := measurable_boxIntervalMinorGreenDifference e z a x' y
    have hG (y : DeletedSite a) : Measurable (G y) := measurable_id.eval_matrix (i := e y.val) (j := e a)
    have hTerm (y : DeletedSite a) (hy : y∈s) :
        (∫⁻ A, scalarSquarePower p (F y A*G y A) ∂μ)≤M := by
      have hAct : OpenAdjacent a.1 y.val.1 := (Finset.mem_filter.mp hy).2
      have h1 : (∫⁻ A, scalarSquarePower q (F y A) ∂μ)^(1/2 : ℝ)≤ENNReal.ofReal (B*Real.exp (t/2)) :=
        (ENNReal.rpow_le_rpow (hMinor x' rfl y hy) (by norm_num : (0:ℝ)≤1/2)).trans
          (ofReal_expEnvelope_root_le B t hB)
      have h2 : (∫⁻ A, scalarSquarePower q (G y A) ∂μ)^(1/2 : ℝ)≤ENNReal.ofReal (2*(W:ℝ)) := by
        have h := lintegral_supportedBoxEntry_squarePower_le P hW (e y.val) (e a)
          (fun _ _ ↦ hR ((hAdj y.val).mpr hAct)) hq.le hq'
        refine (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ)≤1/2)).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ)≤1/2)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
      calc
        _ = ∫⁻ A, (scalarSquarePower q (F y A))^(1/2 : ℝ)*
            (scalarSquarePower q (G y A))^(1/2 : ℝ) ∂μ := by
          simp_rw [scalarSquarePower_root,scalarSquarePower_mul,p]
        _ ≤ _ := (ENNReal.lintegral_mul_norm_pow_le
          (((measurable_scalarSquarePower q).comp (hF y)).aemeasurable)
          (((measurable_scalarSquarePower q).comp (hG y)).aemeasurable)
          (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)).trans
            (mul_le_mul' h1 h2)
    calc
      _ ≤ ∫⁻ A, ∑ y ∈ s, scalarSquarePower p (F y A*G y A) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hSupp] with A hA
        have hC (v : RestrictionExterior e) : A v.val (e a)=0 :=
          hA _ _ (fun h ↦ hNoCut v (hR h))
        rw [boxIntervalPinnedCandidateDifference_eq_sum e z a x' A hC,scalarSquarePower_neg]
        have hSum : (∑ y : DeletedSite a, F y A*G y A) = ∑ y ∈ s, F y A*G y A := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro y _ hy
          have hn : ¬R (e y.val).1 (e a).1 := fun h ↦
            hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hAdj y.val).mp (hR h)⟩)
          have h0 : G y A=0 := hA _ _ hn
          rw [h0,mul_zero]
        change scalarSquarePower p (∑ y : DeletedSite a, F y A*G y A) ≤ _
        rw [hSum]
        exact scalarSquarePower_finset_sum_le hp hp' s (fun y ↦ F y A*G y A)
      _ = ∑ y ∈ s, ∫⁻ A, scalarSquarePower p (F y A*G y A) ∂μ :=
        lintegral_finsetSum s (fun y _ ↦ (measurable_scalarSquarePower p).comp ((hF y).mul (hG y)))
      _ ≤ ∑ _y ∈ s, M := Finset.sum_le_sum hTerm
      _ = (s.card : ℝ≥0∞)*M := by simp
      _ ≤ ENNReal.ofReal (3*(W:ℝ))*M := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
        have hCard : s.card≤3*W :=
          card_activeMinorSites_le OpenAdjacent a (card_open_minorBlockNeighbors_le_two a.1)
        exact mul_le_mul_left (by exact_mod_cast hCard) _
      _ = _ := by
        unfold M
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end NHBandPoisson
