module

public import NHBandPoisson.CrossoverArcCompanionDefectRadial

/-! The damaged independent radial factors have a uniform angular
penalty even when the ordinary source depends on the site. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Prev" => Equiv.symm (finRotate (l+1))

theorem crossoverArc_scaledOrdinaryEnergy_sum_le
    (S : Finset J) (W : ℝ) (c : J→ℂ) (ε : ℂ) {B : ℝ}
    (hε : W*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖c i‖≤B) :
    W*(∑ i∈S,‖ε*c i‖^2)≤B^2 := by
  let L := (l+1:ℝ)
  have hL : 0<L := by unfold L; positivity
  have hW : W*‖ε‖^2=L⁻¹ := by
    rw [← one_div,eq_div_iff hL.ne']
    convert hε using 1
    ring
  have hS : (S.card:ℝ)≤L := by
    have h := Finset.card_le_univ S
    rw [Fintype.card_fin] at h
    unfold L
    exact_mod_cast h
  calc
    _=L⁻¹*(∑ i∈S,‖c i‖^2) := by
      simp only [norm_mul,mul_pow,← Finset.mul_sum,← mul_assoc,hW]
    _≤L⁻¹*((S.card:ℝ)*B^2) := by
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g:=fun _ ↦ B^2) (fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hB i) 2)).trans_eq ?_) (inv_nonneg.mpr hL.le)
      simp only [Finset.sum_const,nsmul_eq_mul]
    _≤L⁻¹*(L*B^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hS (sq_nonneg _)) (inv_nonneg.mpr hL.le)
    _=_ := by rw [← mul_assoc, inv_mul_cancel₀ hL.ne',one_mul]

set_option maxHeartbeats 3600000 in
theorem exists_prod_crossoverArcCompanionDefectRadialFactors_le :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ k : ℕ, 4≤k → ∀ l : ℕ,
      ∀ (S : Finset (Fin (l+1))) (q y : Fin (l+1)→ℝ) (A : ℝ),
      (∀ i∈S,0≤q i ∧ q i≤1/2) → (∀ i,|y i|≤Real.pi) →
      (k+1:ℝ)*(∑ i∈S,q i)≤A →
      let W := (k+1:ℝ)
      let s (i : Fin (l+1)) := (y ((finRotate (l+1)).symm i))^2+(y i)^2
      let T (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
      (∏ i∈S,∫⁻ r,crossoverRankOneDefectRadialDensity k (q i) (T i) r ∂expMeasure W)≤
        ENNReal.ofReal ((C*((k.factorial:ℝ)/W^k))^S.card*
          Real.exp (A-c*W*(∑ i∈S,s i))) := by
  obtain ⟨c,C,hc,hC,H⟩ := exists_crossoverRankOneRadialAngularDefect_le (δ:=1/2)
    (by norm_num) (by norm_num) 2
  refine ⟨c,C,hc,hC,?_⟩
  intro k hk n S q y A hq hy hA W s T
  have hW : 0<W := by unfold W; positivity
  let G := C*((k.factorial:ℝ)/W^k)
  have hG : 0≤G := by unfold G; positivity
  have h (i : Fin (n+1)) (hi : i∈S) :
      (∫⁻ r,crossoverRankOneDefectRadialDensity k (q i) (T i) r ∂expMeasure W)≤
        ENNReal.ofReal (G*Real.exp (W*q i-c*W*s i)) := by
    rw [lintegral_crossoverRankOneDefectRadialDensity _ _ _ _ hW]
    have hQ : q i≤1-1/2 := by linarith only [(hq i hi).2]
    have h₀ := H k (by omega) (by omega) (hq i hi).1 hQ (hy ((finRotate (n+1)).symm i)) (hy i)
    change _≤ENNReal.ofReal (C*crossoverRadialGammaConstant k W (q i)*Real.exp (-c*W*s i)) at h₀
    refine h₀.trans_eq ?_
    congr 1
    unfold G crossoverRadialGammaConstant
    rw [show W*q i-c*W*s i=W*q i+ -c*W*s i by ring,Real.exp_add]
    ring
  refine (Finset.prod_le_prod h).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_sum,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_right hA _))
    (pow_nonneg hG _)

end NHBandPoisson
