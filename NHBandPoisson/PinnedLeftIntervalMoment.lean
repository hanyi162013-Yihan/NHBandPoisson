module

public import NHBandPoisson.PinnedLeftFromRow
public import NHBandPoisson.FractionalProductEnvelope

/-! A change in the left pinned vector is controlled by the row
difference and the minor Green difference. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_pinnedLeftFromRow_intervalDifference_le
    {Ω : Type*} [MeasurableSpace Ω] {W ℓ r : ℕ} (μ : Measure Ω)
    (e : Site W r ↪ Site W ℓ) (A : Ω → BandMatrix W ℓ) (hA : Measurable A)
    (z : ℂ) (a : Site W r) (x : DeletedSite a)
    (b : Ω → Site W ℓ → ℂ) (bSub : Ω → Site W r → ℂ)
    (hb : ∀ j, Measurable (fun ω ↦ b ω j)) (hbSub : ∀ j, Measurable (fun ω ↦ bSub ω j))
    (S : Finset (DeletedSite a))
    (hSupp : ∀ᵐ ω ∂μ, (∀ v : RestrictionExterior e, b ω v.val=0) ∧
      ∀ y : DeletedSite a, y∉S → b ω (e y.val)=0 ∧ bSub ω y.val=0)
    {q : ℝ} (hq : 0<q) (hq' : q≤1) (Bdiff Gfull Bsub Gdiff : ℝ≥0∞)
    (hBdiff : ∀ y∈S, (∫⁻ ω, scalarSquarePower q (b ω (e y.val)-bSub ω y.val) ∂μ)≤Bdiff)
    (hGfull : ∀ y∈S, (∫⁻ ω, scalarSquarePower q
      (boxMinorGreenEntry z (e a) (restrictionOmitEmbedding e a y) (restrictionOmitEmbedding e a x) (A ω)) ∂μ)≤Gfull)
    (hBsub : ∀ y∈S, (∫⁻ ω, scalarSquarePower q (bSub ω y.val) ∂μ)≤Bsub)
    (hGdiff : ∀ y∈S, (∫⁻ ω, scalarSquarePower q (boxIntervalMinorGreenDifference e z a y x (A ω)) ∂μ)≤Gdiff) :
    (∫⁻ ω, scalarSquarePower (q/2) (pinnedLeftFromRow (A ω) z (e a) (b ω) (e x.val) -
      pinnedLeftFromRow ((A ω).submatrix e e) z a (bSub ω) x.val) ∂μ) ≤
      (S.card:ℝ≥0∞)*(Bdiff^(1/2 : ℝ)*Gfull^(1/2 : ℝ)+Bsub^(1/2 : ℝ)*Gdiff^(1/2 : ℝ)) := by
  let p := q/2
  have hp : 0<p := by dsimp [p]; positivity
  have hp' : p≤1/2 := by dsimp [p]; linarith
  let E := restrictionOmitEmbedding e a
  let F (y : DeletedSite a) (ω : Ω) := b ω (e y.val)-bSub ω y.val
  let G (y : DeletedSite a) (ω : Ω) := boxMinorGreenEntry z (e a) (E y) (E x) (A ω)
  let U (y : DeletedSite a) (ω : Ω) := bSub ω y.val
  let V (y : DeletedSite a) (ω : Ω) := boxIntervalMinorGreenDifference e z a y x (A ω)
  have hF (y : DeletedSite a) : Measurable (F y) := (hb (e y.val)).sub (hbSub y.val)
  have hG (y : DeletedSite a) : Measurable (G y) :=
    (measurable_boxMinorGreenEntry z (e a) (E y) (E x)).comp hA
  have hU (y : DeletedSite a) : Measurable (U y) := hbSub y.val
  have hV (y : DeletedSite a) : Measurable (V y) := (measurable_boxIntervalMinorGreenDifference e z a y x).comp hA
  let H (y : DeletedSite a) (ω : Ω) :=
    scalarSquarePower p (F y ω*G y ω)+scalarSquarePower p (U y ω*V y ω)
  have hH (y : DeletedSite a) : Measurable (H y) :=
    ((measurable_scalarSquarePower p).comp ((hF y).mul (hG y))).add
      ((measurable_scalarSquarePower p).comp ((hU y).mul (hV y)))
  have hB₁ (y : DeletedSite a) (hy : y∈S) :
      (∫⁻ ω, scalarSquarePower p (F y ω*G y ω) ∂μ)≤Bdiff^(1/2 : ℝ)*Gfull^(1/2 : ℝ) :=
    (lintegral_scalarSquarePower_mul_two_le μ (F y) (G y) (hF y) (hG y) q).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow (hBdiff y hy) (by norm_num))
        (ENNReal.rpow_le_rpow (hGfull y hy) (by norm_num)))
  have hB₂ (y : DeletedSite a) (hy : y∈S) :
      (∫⁻ ω, scalarSquarePower p (U y ω*V y ω) ∂μ)≤Bsub^(1/2 : ℝ)*Gdiff^(1/2 : ℝ) :=
    (lintegral_scalarSquarePower_mul_two_le μ (U y) (V y) (hU y) (hV y) q).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow (hBsub y hy) (by norm_num))
        (ENNReal.rpow_le_rpow (hGdiff y hy) (by norm_num)))
  calc
    _ ≤ ∫⁻ ω, ∑ y ∈ S, H y ω ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hSupp] with ω hω
      rw [pinnedLeftFromRow_intervalDifference_eq_sum e (A ω) z a x (b ω) (bSub ω) hω.1,
        scalarSquarePower_neg]
      have hSum : (∑ y : DeletedSite a, (F y ω*G y ω+U y ω*V y ω)) =
          ∑ y ∈ S, (F y ω*G y ω+U y ω*V y ω) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        have h0 := hω.2 y hy
        simp only [F,U,h0.1,h0.2,sub_self,zero_mul,zero_add]
      change scalarSquarePower p (∑ y : DeletedSite a, (F y ω*G y ω+U y ω*V y ω))≤_
      rw [hSum]
      exact (scalarSquarePower_finset_sum_le hp hp' S (fun y ↦ F y ω*G y ω+U y ω*V y ω)).trans
        (Finset.sum_le_sum fun y _ ↦ scalarSquarePower_add_le hp hp' _ _)
    _ = ∑ y ∈ S, ∫⁻ ω, H y ω ∂μ := lintegral_finsetSum S (fun y _ ↦ hH y)
    _ ≤ ∑ _y ∈ S, (Bdiff^(1/2 : ℝ)*Gfull^(1/2 : ℝ)+Bsub^(1/2 : ℝ)*Gdiff^(1/2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro y hy
      unfold H
      have he : Measurable (fun ω ↦ scalarSquarePower p (F y ω*G y ω)) :=
        (measurable_scalarSquarePower p).comp ((hF y).mul (hG y))
      rw [lintegral_add_left he]
      exact add_le_add (hB₁ y hy) (hB₂ y hy)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

end NHBandPoisson
