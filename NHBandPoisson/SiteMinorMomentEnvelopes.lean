module

public import NHBandPoisson.SiteMinorDistanceBounds
public import NHBandPoisson.SiteMinorFactorLaws

/-! Exponential envelopes for the two sides of the shortened-block
correction and their product. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

theorem gaussianDiagonalInverseBound_le_of_le_threeQuarters {W : ℕ} (hW : 0 < W)
    {p : ℝ} (hp' : p ≤ 3/4) :
    gaussianDiagonalInverseBound W W p ≤ ENNReal.ofReal (15*(W : ℝ)^2) := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hB : (1 : ℝ) ≤ 3*(W : ℝ) := by linarith
  have hP : (3*(W : ℝ))^p ≤ 3*(W : ℝ) := Real.rpow_le_self_of_one_le hB (by linarith)
  have hInv : (1-p)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  unfold gaussianDiagonalInverseBound
  rw [← ENNReal.ofReal_natCast W,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (W:ℝ)*(5*(3*(W:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (by linarith) hP (by positivity) (by norm_num)
    _ = _ := by ring

theorem ofReal_expEnvelope_rpow_le (P t : ℝ) (hP : 1 ≤ P)
    {r : ℝ} (hr : 0≤r) (hr' : r≤1) :
    (ENNReal.ofReal (P*Real.exp t))^r ≤ ENNReal.ofReal (P*Real.exp (t*r)) := by
  have hP₀ : 0 ≤ P := (by norm_num : (0:ℝ)≤1).trans hP
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr,
    Real.mul_rpow hP₀ (Real.exp_nonneg _),← Real.exp_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le hP hr') (Real.exp_nonneg _))

theorem ofReal_expEnvelope_root_le (P t : ℝ) (hP : 1 ≤ P) :
    (ENNReal.ofReal (P*Real.exp t))^(1/2 : ℝ) ≤ ENNReal.ofReal (P*Real.exp (t/2)) := by
  simpa only [mul_one_div] using ofReal_expEnvelope_rpow_le P t hP
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)

theorem lintegral_minorGreenLeftFactor_le (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hR : ∀ ⦃u v⦄, R u v → R v u) (hW : 0<W) (z : ℂ) (a : Site W ℓ) (x : DeletedSite a)
    (d : Fin ℓ → Fin ℓ → ℕ) (hSelf : d a.1 a.1=0)
    (hTriangle : ∀ i j k, d i k ≤ d i j + d j k)
    (hNeighbor : ∀ u ∈ minorBlockNeighbors R a.1, d u.val a.1 ≤ 1)
    (hCard : (minorBlockNeighbors R a.1).card ≤ 2)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hC : 0≤C) (hc : 0≤c)
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j = 0)
    (hGreen : ∀ b u : DeletedBlock a.1,
      (∫⁻ A, squareMassPower q (deletedBlockGreen (shiftedBandMatrix A z) a.1 b u)
        ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      blockMomentEnvelope W C c (d b.val u.val)) :
    (∫⁻ A, minorGreenLeftFactor q (shiftedBandMatrix A z) a x
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      ENNReal.ofReal (max 1 (4*C*Real.exp c)*(W : ℝ)^18*Real.exp (-c*d x.val.1 a.1/W)) := by
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_assembleSupportedBox P).measurable.aemeasurable).mpr inferInstance
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  by_cases hx : x.val.1=a.1
  · have hF (A : BandMatrix W ℓ) : minorGreenLeftFactor q (shiftedBandMatrix A z) a x=1 := by
      unfold minorGreenLeftFactor
      rw [dite_eq_left hx]
    change (∫⁻ A, minorGreenLeftFactor q (shiftedBandMatrix A z) a x ∂μ) ≤ _
    simp only [hF,hx,hSelf,Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one,
      lintegral_const,measure_univ]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [one_mul] using mul_le_mul (le_max_left (1:ℝ) (4*C*Real.exp c)) (one_le_pow₀ hw : 1≤(W:ℝ)^18)
        zero_le_one (by positivity))
  · let b : DeletedBlock a.1 := ⟨x.val.1,hx⟩
    simp only [minorGreenLeftFactor,dite_eq_right hx]
    have hSum := lintegral_exteriorToShortened_le_sum R hR hW z a b hq hq' hSupp
    refine hSum.trans ((Finset.sum_le_sum fun u _ ↦ mul_le_mul_right (hGreen b u) _).trans ?_)
    have hDist (u : DeletedBlock a.1) (hu : u ∈ minorBlockNeighbors R a.1) :
        d x.val.1 a.1 ≤ d b.val u.val+1 := by
      exact (hTriangle b.val u.val a.1).trans (add_le_add le_rfl (hNeighbor u hu))
    refine (sum_neighborGreenEnvelope_le hW _ hCard _ hDist hC hc).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      (Real.exp_nonneg _)

theorem lintegral_minorGreenRightFactor_le (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (z : ℂ) (a : Site W ℓ) (x : DeletedSite a)
    (d : Fin ℓ → Fin ℓ → ℕ) (hSelf : d a.1 a.1=0)
    (hTriangle : ∀ i j k, d i k ≤ d i j + d j k)
    (hNeighbor : ∀ u ∈ minorBlockNeighbors R a.1, d a.1 u.val ≤ 1)
    (hCard : (minorBlockNeighbors R a.1).card ≤ 2)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hC : 0≤C) (hc : 0≤c)
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j = 0)
    (hGreen : ∀ b u : DeletedBlock a.1,
      (∫⁻ A, squareMassPower q (deletedBlockGreen (shiftedBandMatrix A z) a.1 b u)
        ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      blockMomentEnvelope W C c (d b.val u.val)) :
    (∫⁻ A, minorGreenRightFactor q (shiftedBandMatrix A z) a x
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      ENNReal.ofReal (max 1 (4*C*Real.exp c)*(W : ℝ)^18*Real.exp (-c*d a.1 x.val.1/W)) := by
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_assembleSupportedBox P).measurable.aemeasurable).mpr inferInstance
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  by_cases hx : x.val.1=a.1
  · have hF (A : BandMatrix W ℓ) : minorGreenRightFactor q (shiftedBandMatrix A z) a x=1 := by
      unfold minorGreenRightFactor
      rw [dite_eq_left hx]
    change (∫⁻ A, minorGreenRightFactor q (shiftedBandMatrix A z) a x ∂μ) ≤ _
    simp only [hF,hx,hSelf,Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one,
      lintegral_const,measure_univ]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [one_mul] using mul_le_mul (le_max_left (1:ℝ) (4*C*Real.exp c)) (one_le_pow₀ hw : 1≤(W:ℝ)^18)
        zero_le_one (by positivity))
  · let b : DeletedBlock a.1 := ⟨x.val.1,hx⟩
    simp only [minorGreenRightFactor,dite_eq_right hx]
    have hSum := lintegral_shortenedToExterior_le_sum R hW z a b hq hq' hSupp
    refine hSum.trans ((Finset.sum_le_sum fun u _ ↦ mul_le_mul_right (hGreen u b) _).trans ?_)
    have hDist (u : DeletedBlock a.1) (hu : u ∈ minorBlockNeighbors R a.1) :
        d a.1 x.val.1 ≤ d u.val b.val+1 := by
      have h := (hTriangle a.1 u.val b.val).trans (add_le_add (hNeighbor u hu) le_rfl)
      simpa only [add_comm 1] using h
    refine (sum_neighborGreenEnvelope_le hW _ hCard _ hDist hC hc).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      (Real.exp_nonneg _)

end NHBandPoisson
