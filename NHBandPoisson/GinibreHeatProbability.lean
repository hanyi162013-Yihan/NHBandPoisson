module

public import NHBandPoisson.GinibreHeatWeylReal
public import NHBandPoisson.GinibreHeatGlobalBound
public import NHBandPoisson.GinibreHeatLocalPositive
public import NHBandPoisson.GinibreHeatTotalVariation

/-! Outside the local chart the weighted heat density is exponentially
small. The normalized real convolution semigroup is therefore nonnegative. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "U" => ComplexUnitary F
local notation "H" => complexUnitaryHaar F
local notation "ω" => Measure.pi (fun _ : F ↦ (AddCircle.haarAddCircle : Measure A))

def ginibreHeatAbsoluteExcess (k : ℕ) (t : ℝ) (u : ComplexUnitary (Fin k)) : ℝ :=
  ‖ginibreUnitarySpectralHeat k t u‖ - ginibreUnitaryHeatReal k t u

theorem continuous_ginibreHeatAbsoluteExcess (k : ℕ) (t : ℝ) :
    Continuous (ginibreHeatAbsoluteExcess k t) :=
  (ginibreUnitarySpectralHeat k t).continuous.norm.sub (continuous_ginibreUnitaryHeatReal k t)

theorem ginibreHeatAbsoluteExcess_nonneg (t : ℝ) (u : U) :
    0≤ginibreHeatAbsoluteExcess k t u :=
  sub_nonneg.mpr (Complex.re_le_norm _)

theorem integral_ginibreHeatAbsoluteExcess (t : ℝ) (ht : 0<t) :
    (∫ u : U, ginibreHeatAbsoluteExcess k t u ∂H)=ginibreUnitarySpectralHeatL1 k t-1 := by
  have h (f : U → ℝ) (hf : Continuous f) : Integrable f H :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold ginibreHeatAbsoluteExcess
  rw [integral_sub (h _ (ginibreUnitarySpectralHeat k t).continuous.norm)
    (h _ (continuous_ginibreUnitaryHeatReal k t)),integral_ginibreUnitaryHeatReal k t ht]
  rfl

theorem exists_ginibreUnitarySpectralHeatL1_small_time (rank : ℕ) :
    ∃ t₀ C b : ℝ, 0<t₀ ∧ 0<C ∧ 0<b ∧ ∀ t : ℝ, 0<t → t≤t₀ →
      ginibreUnitarySpectralHeatL1 rank t≤1+C*Real.exp (-b/t) := by
  let δ := ginibreHeatChartRadius rank
  let b := δ^2/8
  let m := (rank:ℝ)^2/2
  have hδ : 0<δ := ginibreHeatChartRadius_pos rank
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨T,hT,hT₁,hLocal⟩ := exists_ginibreHeatAngleReadout_re_pos rank
  obtain ⟨S,hS,hAbsorb⟩ := ginibreHeat_neg_rpow_absorb m b hb
  obtain ⟨C,hC,hGlobal⟩ := exists_ginibreHeatAngleReadout_weighted_bound rank
  let t₀ := min T S
  refine ⟨t₀,2*C,b,lt_min hT hS,by positivity,hb,fun t ht ht₀ ↦ ?_⟩
  let G := ComplexUnitary (Fin rank)
  let w := Measure.pi (fun _ : Fin rank ↦ (AddCircle.haarAddCircle : Measure A))
  let f := ginibreHeatAbsoluteExcess rank t
  have hf : Continuous f := continuous_ginibreHeatAbsoluteExcess rank t
  have hClass (u v : G) : f (u*v*u⁻¹)=f v := by
    unfold f ginibreHeatAbsoluteExcess ginibreUnitaryHeatReal
    rw [ginibreUnitarySpectralHeat_conj t ht]
  have htT := ht₀.trans (min_le_left T S)
  have htS := ht₀.trans (min_le_right T S)
  have hPoint (x : Fin rank → A) :
      ginibreCircularWeylWeight x*f (ginibreAngleDiagonalUnitary x) ≤ 2*C*Real.exp (-b/t) := by
    obtain ⟨θ,hθ,hx⟩ := exists_ginibrePrincipalAngles x
    rw [← hx]
    let K := ginibreHeatAngleReadout t θ
    let W := ginibreCircularWeylWeight (fun i : Fin rank ↦ (θ i:A))
    have hW : 0≤W := sq_nonneg _
    change W*(‖K‖-K.re)≤_
    by_cases hc : ∀ i, |θ i|<δ
    · have hK : (K.re:ℂ)=K := ofReal_ginibreUnitaryHeatReal rank t ht _
      have h := hLocal t θ ht htT hc
      rw [← hK,Complex.norm_real,Real.norm_of_nonneg (show 0≤K.re from h.le),
        Complex.ofReal_re,sub_self,mul_zero]
      positivity
    · push Not at hc
      obtain ⟨j,hj⟩ := hc
      have hSum : δ^2≤∑ i : Fin rank, (θ i)^2 := by
        have hj' : δ^2≤(θ j)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hj 2
        exact hj'.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ i)) (Finset.mem_univ j))
      have hEx : Real.exp (-(∑ i : Fin rank, (θ i)^2)/(4*t))≤Real.exp (-(2*b)/t) := by
        apply Real.exp_le_exp.mpr
        unfold b
        rw [show (-(2*(δ^2/8))/t)=(-δ^2)/(4*t) by ring]
        exact div_le_div_of_nonneg_right (neg_le_neg hSum) (by positivity)
      have hK := hGlobal t θ ht (htT.trans hT₁) hθ
      change W*‖K‖ ≤ C*t^(-(rank:ℝ)^2/2)*Real.exp (-(∑ i : Fin rank, (θ i)^2)/(4*t)) at hK
      rw [show -(rank:ℝ)^2/2 = -m by dsimp [m]; ring] at hK
      have hA : ‖K‖-K.re≤2*‖K‖ := by
        linarith [neg_abs_le K.re,Complex.abs_re_le_norm K]
      calc
        _ ≤ W*(2*‖K‖) := mul_le_mul_of_nonneg_left hA hW
        _ = 2*(W*‖K‖) := by ring
        _ ≤ 2*(C*t^(-m)*Real.exp (-(∑ i : Fin rank, (θ i)^2)/(4*t))) :=
          mul_le_mul_of_nonneg_left hK zero_le_two
        _ ≤ 2*(C*t^(-m)*Real.exp (-(2*b)/t)) := by gcongr
        _ = (2*C)*(t^(-m)*Real.exp (-(2*b)/t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hAbsorb t ht htS) (by positivity)
  have hInt : Integrable (fun x : Fin rank → A ↦
      ginibreCircularWeylWeight x*f (ginibreAngleDiagonalUnitary x)) w :=
    (continuous_ginibreCircularWeylWeight.mul
      (hf.comp continuous_ginibreAngleDiagonalUnitary)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntegral : (∫ x : Fin rank → A, ginibreCircularWeylWeight x*f
      (ginibreAngleDiagonalUnitary x) ∂w) ≤ 2*C*Real.exp (-b/t) := by
    have h := integral_mono hInt (integrable_const (2*C*Real.exp (-b/t))) hPoint
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hD : (1:ℝ)≤(rank.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos rank
  have hEq := integral_ginibreUnitaryHaar_class_function_real f hf hClass
  change (∫ u : G, ginibreHeatAbsoluteExcess rank t u ∂complexUnitaryHaar (Fin rank))=_ at hEq
  rw [integral_ginibreHeatAbsoluteExcess t ht] at hEq
  have h := (mul_le_mul_of_nonneg_left hIntegral (by positivity : 0≤(rank.factorial:ℝ)⁻¹)).trans
    (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hD))
  linarith

theorem ginibreUnitaryHeatReal_nonneg (t : ℝ) (ht : 0<t) (u : U) :
    0≤ginibreUnitaryHeatReal k t u := by
  obtain ⟨t₀,C,b,ht₀,hC,hb,hSmall⟩ := exists_ginibreUnitarySpectralHeatL1_small_time k
  have hL := ginibreUnitarySpectralHeatL1_eq_one_of_small_time_bound k t t₀ C b ht ht₀ hC.le hb hSmall
  have h := integral_ginibreHeatAbsoluteExcess t ht (k:=k)
  rw [hL,sub_self] at h
  let f := ginibreHeatAbsoluteExcess k t
  have hC' : Continuous f := continuous_ginibreHeatAbsoluteExcess k t
  have hf : Integrable f H := hC'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAE : f =ᵐ[H] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (ginibreHeatAbsoluteExcess_nonneg t)) hf).mp h
  let : Measure.IsOpenPosMeasure H := by
    rw [complexUnitaryHaar_eq_haarMeasure]
    infer_instance
  have hE : f=(fun _ ↦ 0) := (hC'.ae_eq_iff_eq H continuous_const).mp hAE
  have hu := congrFun hE u
  change ‖ginibreUnitarySpectralHeat k t u‖-ginibreUnitaryHeatReal k t u=0 at hu
  linarith [norm_nonneg (ginibreUnitarySpectralHeat k t u)]

end NHBandPoisson
