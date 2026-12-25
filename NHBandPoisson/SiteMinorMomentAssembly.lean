module

public import NHBandPoisson.SiteMinorMomentEnvelopes

/-! The single-site minor inherits fractional-moment decay by averaging
the shortened diagonal block and applying Cauchy--Schwarz to its two sides. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem lintegral_siteMinorGreen_le {W ℓ : ℕ} (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hR : ∀ ⦃u v⦄, R u v → R v u) (hW : 0<W) (z : ℂ) (a : Site W ℓ) (x y : DeletedSite a)
    (haa : R a.1 a.1) (d : Fin ℓ → Fin ℓ → ℕ) (hSelf : d a.1 a.1=0)
    (hSymm : ∀ i j, d i j = d j i) (hTriangle : ∀ i j k, d i k ≤ d i j + d j k)
    (hNeighbor : ∀ u ∈ minorBlockNeighbors R a.1, d a.1 u.val ≤ 1)
    (hCard : (minorBlockNeighbors R a.1).card ≤ 2)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0<c)
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j = 0)
    (hDet : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      (principalMinor (shiftedBandMatrix A z) a).det ≠ 0 ∧
        (deletedBlockMatrix (shiftedBandMatrix A z) a.1).det ≠ 0)
    (hGreen : ∀ b u : DeletedBlock a.1,
      (∫⁻ A, squareMassPower q (deletedBlockGreen (shiftedBandMatrix A z) a.1 b u)
        ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      blockMomentEnvelope W C c (d b.val u.val)) :
    (∫⁻ A, scalarSquarePower (q/2) ((principalMinor (shiftedBandMatrix A z) a)⁻¹ x y)
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      ENNReal.ofReal ((max 1 C+15*(max 1 (4*C*Real.exp c))^2)*(W:ℝ)^38 *
        Real.exp (-(c/2)*d x.val.1 y.val.1/W)) := by
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_assembleSupportedBox P).measurable.aemeasurable).mpr inferInstance
  let p := q/2
  have hp : 0<p := by dsimp [p]; positivity
  have hp' : p≤1/2 := by dsimp [p]; linarith
  let T (A : BandMatrix W ℓ) := shiftedBandMatrix A z
  let F (r : ℝ) (A : BandMatrix W ℓ) := minorGreenExteriorFactor r (T A) a x y
  let L (r : ℝ) (A : BandMatrix W ℓ) := minorGreenLeftFactor r (T A) a x
  let U (r : ℝ) (A : BandMatrix W ℓ) := minorGreenRightFactor r (T A) a y
  let S (A : BandMatrix W ℓ) := squareMassPower p (shortenedBlockSchurInverse (T A) a)
  let g (A : BandMatrix W ℓ) := L p A * U p A
  let D := max 1 C
  let B := max 1 (4*C*Real.exp c)
  let E (k : ℕ) := Real.exp (-(c/2)*k/W)
  let i := x.val.1
  let j := y.val.1
  let a₀ := a.1
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hP₁ : 1 ≤ D*(W:ℝ)^17 := by
    simpa only [one_mul] using mul_le_mul (le_max_left (1:ℝ) C) (one_le_pow₀ hw : 1≤(W:ℝ)^17)
      zero_le_one (by positivity)
  have hP₂ : 1 ≤ B*(W:ℝ)^18 := by
    simpa only [one_mul] using mul_le_mul (le_max_left (1:ℝ) (4*C*Real.exp c))
      (one_le_pow₀ hw : 1≤(W:ℝ)^18) zero_le_one (by positivity)
  have hF (r : ℝ) : Measurable (F r) := measurable_minorGreenExteriorFactor a x y z r
  have hL (r : ℝ) : Measurable (L r) := measurable_minorGreenLeftFactor a x z r
  have hU (r : ℝ) : Measurable (U r) := measurable_minorGreenRightFactor a y z r
  have hg : Measurable g := (hL p).mul (hU p)
  have hExtQ : (∫⁻ A, F q A ∂μ) ≤ blockMomentEnvelope W C c (d i j) := by
    by_cases h : x.val.1≠a.1 ∧ y.val.1≠a.1
    · simpa only [F,minorGreenExteriorFactor,dite_eq_left h] using hGreen ⟨_,h.1⟩ ⟨_,h.2⟩
    · simp only [F,minorGreenExteriorFactor,dite_eq_right h,lintegral_zero,zero_le]
  have hExt : (∫⁻ A, F p A ∂μ) ≤ ENNReal.ofReal (D*(W:ℝ)^17*E (d i j)) := by
    have hqD := hExtQ.trans (blockMomentEnvelope_mono (le_max_right (1:ℝ) C)
      (zero_le_one.trans (le_max_left (1:ℝ) C)) (le_refl c))
    calc
      _ = ∫⁻ A, (F q A)^(1/2 : ℝ) ∂μ := lintegral_congr fun A ↦
        (minorGreenExteriorFactor_root (T A) a x y q).symm
      _ ≤ (∫⁻ A, F q A ∂μ)^(1/2 : ℝ) :=
        lintegral_fractionalPower_le_of_probability μ _ (hF q) (by norm_num) (by norm_num)
      _ ≤ (blockMomentEnvelope W D c (d i j))^(1/2 : ℝ) := ENNReal.rpow_le_rpow hqD (by norm_num)
      _ ≤ _ := by
        have he : (-c*(d i j : ℝ)/W)/2= -(c/2)*d i j/W := by ring
        simpa only [blockMomentEnvelope,E,he] using ofReal_expEnvelope_root_le _ (-c*(d i j : ℝ)/W) hP₁
  have hLeft := lintegral_minorGreenLeftFactor_le R hR hW z a x d hSelf hTriangle
    (fun u hu ↦ (hSymm u.val a₀).symm ▸ hNeighbor u hu) hCard hq (by linarith) hC.le hc.le hSupp hGreen
  have hRight := lintegral_minorGreenRightFactor_le R hW z a y d hSelf hTriangle
    hNeighbor hCard hq (by linarith) hC.le hc.le hSupp hGreen
  have hRoot (k : ℕ) :
      (ENNReal.ofReal (B*(W:ℝ)^18*Real.exp (-c*k/W)))^(1/2 : ℝ) ≤
        ENNReal.ofReal (B*(W:ℝ)^18*E k) := by
    have he : (-c*(k:ℝ)/W)/2= -(c/2)*k/W := by ring
    simpa only [E,he] using ofReal_expEnvelope_root_le _ (-c*(k:ℝ)/W) hP₂
  have hProd :
      (∫⁻ A, g A ∂μ) ≤ ENNReal.ofReal (B*(W:ℝ)^18*E (d i a₀)) *
        ENNReal.ofReal (B*(W:ℝ)^18*E (d a₀ j)) := by
    calc
      _ = ∫⁻ A, (L q A)^(1/2 : ℝ)*(U q A)^(1/2 : ℝ) ∂μ := by
        apply lintegral_congr
        intro A
        change _ = (minorGreenLeftFactor q (T A) a x)^(1/2 : ℝ) *
          (minorGreenRightFactor q (T A) a y)^(1/2 : ℝ)
        rw [minorGreenLeftFactor_root,minorGreenRightFactor_root]
      _ ≤ (∫⁻ A, L q A ∂μ)^(1/2 : ℝ) * (∫⁻ A, U q A ∂μ)^(1/2 : ℝ) :=
        ENNReal.lintegral_mul_norm_pow_le (hL q).aemeasurable (hU q).aemeasurable
          (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := mul_le_mul'
        ((ENNReal.rpow_le_rpow hLeft (by norm_num : (0:ℝ)≤1/2)).trans (hRoot _))
        ((ENNReal.rpow_le_rpow hRight (by norm_num : (0:ℝ)≤1/2)).trans (hRoot _))
  have hFixed : ∀ A B, blockExteriorEq a₀ A B → g A=g B := by
    intro A B h
    exact congrArg₂ (·*·) (minorGreenLeftFactor_eq_of_exterior h x z p)
      (minorGreenRightFactor_eq_of_exterior h y z p)
  have hS := lintegral_shortenedBlockSchurInverse_weighted_le P hW a (fun _ _ ↦ haa) z hp
    (hp'.trans_lt (by norm_num)) g hg hFixed
  have hD := gaussianDiagonalInverseBound_le_of_le_threeQuarters hW (hp'.trans (by norm_num))
  have hExp : E (d i a₀)*E (d a₀ j)≤E (d i j) := by
    unfold E
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hT : (d i j : ℝ) ≤ (d i a₀ : ℝ)+(d a₀ j : ℝ) := by exact_mod_cast hTriangle i a₀ j
    linarith [mul_le_mul_of_nonpos_left hT (show -(c/2)≤0 by linarith)]
  have hEN (k : ℕ) : 0 ≤ E k := Real.exp_nonneg _
  have hBW : 0 ≤ B := zero_le_one.trans (le_max_left ..)
  have hDW : 0 ≤ D := zero_le_one.trans (le_max_left ..)
  calc
    _ ≤ ∫⁻ A, F p A+S A*g A ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hDet] with A hA
      exact scalarSquarePower_principalMinor_inv_le (T A) a hA.1 hA.2 x y hp hp'
    _ = (∫⁻ A, F p A ∂μ)+(∫⁻ A, S A*g A ∂μ) := lintegral_add_left (hF p) _
    _ ≤ ENNReal.ofReal (D*(W:ℝ)^17*E (d i j)) +
        ENNReal.ofReal (15*(W:ℝ)^2) * (ENNReal.ofReal (B*(W:ℝ)^18*E (d i a₀)) *
          ENNReal.ofReal (B*(W:ℝ)^18*E (d a₀ j))) := add_le_add hExt (hS.trans (mul_le_mul' hD hProd))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0≤B*(W:ℝ)^18*E (d i a₀)),
        ← ENNReal.ofReal_mul (by positivity : 0≤15*(W:ℝ)^2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ (D+15*B^2)*(W:ℝ)^38*E (d i j)
      have hW17 : (W:ℝ)^17 ≤ (W:ℝ)^38 := pow_le_pow_right₀ hw (by decide)
      have h1 : D*(W:ℝ)^17*E (d i j) ≤ D*(W:ℝ)^38*E (d i j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW17 hDW) (hEN _)
      have h2 : (15*B^2*(W:ℝ)^38)*(E (d i a₀)*E (d a₀ j)) ≤
          (15*B^2*(W:ℝ)^38)*E (d i j) := mul_le_mul_of_nonneg_left hExp (by positivity)
      convert add_le_add h1 h2 using 1 <;> ring

end NHBandPoisson
