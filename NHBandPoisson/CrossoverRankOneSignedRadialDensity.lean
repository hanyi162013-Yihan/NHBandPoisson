module

public import NHBandPoisson.CrossoverRankOnePhysicalRadialFubini

/-! The canonical border defines the full integrated signed
density by a formula that is measurable in the free parameters. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "A" => ((X × Fin l) ⊕ X)
local notation "S" => J ⊕ J
local notation "U" => Unit ⊕ Unit
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOneSignedRadialIntegral (k : ℕ) (a : ℂ) (b y : J → ℝ) : ℂ :=
  ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
    (∫ r : J → ℝ, (∏ i : J, (((‖a‖^2:ℝ):ℂ)+
      crossoverRankOneAngularFactor (y (Prev i)) (y i)*(r i:ℂ))^k)*
      (crossoverRankOneCanonicalBorder b y (crossoverRankOneRegularSiteEdge b y
        (fun i ↦ (r i:ℂ)) a)).det ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ)))

theorem crossoverRankOneSignedRadialIntegral_eq_physical
    (b y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ))
    (Q₀ : Matrix A (X × Fin l) ℂ)
    (hQ₀ : Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ)
    (k : ℕ) (a : ℂ) :
    crossoverRankOneSignedRadialIntegral k a b y =
      crossoverRankOnePhysicalRegularRadialIntegral k a b y Q₀ := by
  obtain ⟨_,_,H⟩ := exists_crossoverRankOneSiteDeterminant_eq_canonical_border_of_unitary b y m hy Q₀ hQ₀
  unfold crossoverRankOneSignedRadialIntegral
  rw [crossoverRankOnePhysicalRegularRadialIntegral_eq_integral_full]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun r ↦ ?_
  unfold crossoverRankOnePhysicalRadialIntegrand
  rw [(H (fun i ↦ (r i:ℂ)) a).2]
  ring

private theorem measurable_crossoverRankOneCanonicalBorder {Ω : Type*} [MeasurableSpace Ω]
    {b y : Ω → J → ℝ} {D : Ω → Matrix S S ℂ}
    (hb : Measurable b) (hy : Measurable y) (hD : Measurable D) :
    Measurable (fun x ↦ crossoverRankOneCanonicalBorder (b x) (y x) (D x)) := by
  let F (x : Ω) := crossoverRankOnePhysicalMass (b x)
  let u (x : Ω) := crossoverRankOneAngularScalar (y x)
  let v (x : Ω) := crossoverRankOnePositiveNormal (F x)
  let z (x : Ω) := crossoverRankOneReciprocalNormal (F x)
  have hF : Measurable F := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [F,crossoverRankOnePhysicalMass,cyclicPrefixValues_eq_sum_prefixBonds]
    fun_prop
  have hu : Measurable u := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [u,crossoverRankOneAngularScalar_eq_exp,cyclicPrefixValues_eq_sum_prefixBonds]
    fun_prop
  have hv : Measurable v := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    unfold v crossoverRankOnePositiveNormal
    fun_prop
  have hz : Measurable z := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    unfold z crossoverRankOneReciprocalNormal
    fun_prop
  have hPair {p q : Ω → J → ℂ} (hp : Measurable p) (hq : Measurable q) :
      Measurable (fun x ↦ crossoverPairedNormalColumns (p x) (q x)) := by
    apply measurable_pi_iff.mpr
    rintro (i|i)
    all_goals
      apply measurable_pi_iff.mpr
      rintro (j|j)
      all_goals
        simp only [crossoverPairedNormalColumns,Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply,Matrix.zero_apply]
        fun_prop
  have hL := hPair (p:=fun x i ↦ u x i*v x i) (q:=fun x i ↦ (z x i:ℂ))
    (measurable_pi_iff.mpr fun i ↦ by fun_prop) (measurable_pi_iff.mpr fun i ↦ by fun_prop)
  have hR := hPair (p:=fun x i ↦ (v x i:ℂ)) (q:=fun x i ↦ u x i*z x i)
    (measurable_pi_iff.mpr fun i ↦ by fun_prop) (measurable_pi_iff.mpr fun i ↦ by fun_prop)
  apply measurable_pi_iff.mpr
  rintro (i|i)
  all_goals
    apply measurable_pi_iff.mpr
    rintro (j|j)
    all_goals
      simp only [crossoverRankOneCanonicalBorder,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.conjTranspose_apply]
      change Measurable (fun x ↦ _)
      first | exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hD) |
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hR) |
        exact continuous_star.measurable.comp ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hL)) |
        exact measurable_const

set_option maxHeartbeats 1400000 in
theorem measurable_crossoverRankOneSignedRadialIntegral {Ω : Type*} [MeasurableSpace Ω]
    (hL : 3≤l+1) {b y : Ω → J → ℝ} (hb : Measurable b) (hy : Measurable y) (k : ℕ) (a : ℂ) :
    Measurable (fun x ↦ crossoverRankOneSignedRadialIntegral k a (b x) (y x)) := by
  let W := (k+1:ℝ)
  letI : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure (by unfold W; positivity)
  let R (x : Ω × (J → ℝ)) (i : J) := (x.2 i:ℂ)
  have hR : Measurable R := measurable_pi_iff.mpr fun i ↦
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have hD := measurable_crossoverRankOneRegularSiteEdge hL a (hb.comp measurable_fst) (hy.comp measurable_fst) hR
  have hBorder := measurable_crossoverRankOneCanonicalBorder (hb.comp measurable_fst) (hy.comp measurable_fst) hD
  have hDet : Measurable (fun x : Ω × (J → ℝ) ↦ (crossoverRankOneCanonicalBorder (b x.1) (y x.1)
      (crossoverRankOneRegularSiteEdge (b x.1) (y x.1) (R x) a)).det) :=
    ((continuous_id.matrix_det : Continuous (fun M : Matrix (S⊕U) (S⊕U) ℂ ↦ M.det)).measurable.comp hBorder)
  have hProd : Measurable (fun x : Ω × (J → ℝ) ↦ ∏ i : J,
      (((‖a‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y x.1 (Prev i)) (y x.1 i)*R x i)^k) := by
    apply Finset.measurable_prod
    intro i _
    have h₀ : Measurable (fun x : Ω × (J → ℝ) ↦ y x.1 (Prev i)) :=
      (measurable_pi_apply (Prev i)).comp (hy.comp measurable_fst)
    have h₁ : Measurable (fun x : Ω × (J → ℝ) ↦ y x.1 i) :=
      (measurable_pi_apply i).comp (hy.comp measurable_fst)
    unfold crossoverRankOneAngularFactor
    fun_prop
  let f (x : Ω) (r : J → ℝ) :=
    (∏ i : J, (((‖a‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y x (Prev i)) (y x i)*(r i:ℂ))^k)*
      (crossoverRankOneCanonicalBorder (b x) (y x)
        (crossoverRankOneRegularSiteEdge (b x) (y x) (fun i ↦ (r i:ℂ)) a)).det
  have hf : StronglyMeasurable (Function.uncurry f) := (hProd.mul hDet).stronglyMeasurable
  have hInt := hf.integral_prod_right (ν := Measure.pi (fun _ : J ↦ expMeasure W))
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    (continuous_crossoverRankOnePhysicalReciprocalJacobian.measurable.comp hb))).mul hInt.measurable

end NHBandPoisson
