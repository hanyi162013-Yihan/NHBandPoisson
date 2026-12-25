module

public import NHBandPoisson.GinibreFrameFrozenShiftMoments
public import NHBandPoisson.GinibreFrameConditionalWeights
public import NHBandPoisson.BoxResolventMoments

/-! Integrating the independent shear coordinates leaves a moment of
the frozen centered weights and the inverse mean weight. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "R" => GinibreTangentShearComponent k
local notation "T" => RingIncrements (n+1)
local notation "M" => Matrix D D ℂ

set_option maxHeartbeats 2500000 in
theorem measurable_ginibreFrameFrozenShift_apply (j : D) :
    Measurable (fun w : (I → M) × (R → T) ↦
      ginibreFrameRowMeanShift w.1 (ginibreTangentConjugateShearRow w.2) j) := by
  let A := (I → M) × (R → T)
  have hSite (i : I) : Measurable (fun w : A ↦ w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hSum : Measurable (fun w : A ↦ ∑ i, w.1 i) := by
    apply Measurable.of_eval_matrix
    intro a b
    simp only [Matrix.sum_apply]
    exact Finset.measurable_fun_sum _ (fun i _ ↦ (hSite i).eval_matrix)
  have hInv : Measurable (fun w : A ↦ (∑ i, w.1 i)⁻¹) :=
    measurable_complexMatrixInverse.comp hSum
  have hRow (i : D) : Measurable (fun w : A ↦
      -(∑ l, (ginibreTangentConjugateShearRow w.2 l ᵥ* w.1 l) i)) :=
    (measurable_ginibreWeightedShear_sum Finset.univ i).neg
  have hEntry (i : D) : Measurable (fun w : A ↦ (∑ l, w.1 l)⁻¹ i j) := hInv.eval_matrix
  unfold ginibreFrameRowMeanShift
  simp only [Matrix.vecMul,dotProduct,Pi.neg_apply,Finset.sum_apply]
  exact Finset.measurable_fun_sum _ (fun i _ ↦ (hRow i).mul (hEntry i))

set_option maxHeartbeats 4000000 in
theorem exists_lintegral_ginibreFrameRowShift_pow_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ∀ (n : ℕ) {Ω : Type} [MeasurableSpace Ω] (ν₀ : Measure Ω)
        (E : Ω → Fin (n+1) → Matrix (Fin k) (Fin k) ℂ) (j : Fin k)
        (A B : Ω → ℝ), (∀ ω, IsUnit (∑ i, E ω i).det) →
        (∀ ω, 0<A ω) → (∀ ω, 0<B ω) →
        (∀ ω i a b, ‖(E ω i-1) a b‖≤A ω) →
        (∀ ω a b, ‖(ginibreFrameMeanWeight (E ω))⁻¹ a b‖≤B ω) →
        let ρ := Measure.pi (fun _ : GinibreTangentShearComponent k ↦
          (quadraticRingGaussianIncrementLaw q W n : Measure (RingIncrements (n+1))))
        let m := (p+1)*2
        (∫⁻ z, ENNReal.ofReal (‖ginibreFrameRowMeanShift (E z.1)
          (ginibreTangentConjugateShearRow z.2) j‖^m) ∂ν₀.prod ρ) ≤
          ENNReal.ofReal C*∫⁻ ω, ENNReal.ofReal
            ((A ω*B ω*Real.sqrt ((n+1:ℝ)/W)/(n+1))^m) ∂ν₀ := by
  obtain ⟨C,hC,hRow⟩ := exists_ginibreFrameFrozenRowShift_evenMoments hδ hδ' k p
  refine ⟨C,hC,?_⟩
  intro q W hq hq' hW n Ω _ ν₀ E j A B hE hA hB hΔ hDet ρ m
  let P := Ω × (GinibreTangentShearComponent k → RingIncrements (n+1))
  let F (z : P) := ENNReal.ofReal
    (‖ginibreFrameRowMeanShift (E z.1) (ginibreTangentConjugateShearRow z.2) j‖^m)
  let G (ω : Ω) := (A ω*B ω*Real.sqrt ((n+1:ℝ)/W)/(n+1))^m
  have hPt (ω : Ω) : (∫⁻ x, F (ω,x) ∂ρ)≤ENNReal.ofReal C*ENNReal.ofReal (G ω) := by
    let Z (x : GinibreTangentShearComponent k → RingIncrements (n+1)) :=
      ‖ginibreFrameRowMeanShift (E ω) (ginibreTangentConjugateShearRow x) j‖^m
    have hI : Integrable Z ρ ∧ (∫ x, Z x ∂ρ)≤C*G ω :=
      hRow hq hq' hW n (E ω) (hE ω) j (hA ω) (hB ω) (hΔ ω) (hDet ω)
    change (∫⁻ x, ENNReal.ofReal (Z x) ∂ρ)≤_
    rw [← ofReal_integral_eq_lintegral_ofReal hI.1 (ae_of_all _ fun _ ↦ by unfold Z; positivity),
      ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hI.2
  change (∫⁻ z, F z ∂ν₀.prod ρ)≤ENNReal.ofReal C*∫⁻ ω, ENNReal.ofReal (G ω) ∂ν₀
  refine (lintegral_prod_le F).trans ((lintegral_mono hPt).trans_eq ?_)
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

section

local notation "K" => GinibreHermitianComponent (k+1)
local notation "F" => GinibreTangentFrozenComponent k

def ginibreFrameTangentRowShift (x : K → T) : D → ℂ :=
  let z := ginibreTangentRowSplit k n x
  ginibreFrameRowMeanShift (ginibreTangentFrozenClosingWeight z.1) (ginibreTangentConjugateShearRow z.2)

set_option maxHeartbeats 2600000 in
theorem measurable_ginibreFrameTangentRowShift_apply (j : D) :
    Measurable (fun x : K → T ↦ ginibreFrameTangentRowShift x j) := by
  let e := ginibreTangentRowSplit k n
  let r (z : (F → T) × (R → T)) : (I → M) × (R → T) := (ginibreTangentFrozenClosingWeight z.1,z.2)
  have hf : Measurable (fun z : (F → T) × (R → T) ↦ ginibreTangentFrozenClosingWeight z.1) :=
    (measurable_ginibreTangentFrozenClosingWeight (k:=k) (n:=n)).comp measurable_fst
  have hr : Measurable r := hf.prodMk measurable_snd
  have h := (measurable_ginibreFrameFrozenShift_apply j).comp (hr.comp e.measurable)
  exact h

theorem isUnit_det_sum_ginibreTangentFrozenClosingWeight (f : F → T) :
    IsUnit (∑ i, ginibreTangentFrozenClosingWeight f i).det :=
  isUnit_det_sum_ginibreFrameClosingRowWeight _ _

end

end NHBandPoisson
