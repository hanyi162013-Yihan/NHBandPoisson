module

public import NHBandPoisson.CrossoverConeCoupledFactorPointwise
public import NHBandPoisson.CrossoverConeCoupledGramSecondMoment

/-! The two factors have second moments of order t, and the
mean-square difference is controlled by the normalized coupling. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

/-- Mean-square displacement estimates for the two factor marginals
and for their difference under a coupling. -/
structure CrossoverConeFactorDisplacementSecondMoments {k : ℕ}
    (ν : ProbabilityMeasure Z[k]) (a b d : ℝ) : Prop where
  left_memLp : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-1)) 2 (ν : Measure Z[k])
  right_memLp : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.2-1)) 2 (ν : Measure Z[k])
  diff_memLp : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-q.2)) 2 (ν : Measure Z[k])
  left_square : (∫ q : Z[k], ‖q.1-1‖^2 ∂(ν : Measure Z[k])) ≤ a
  right_square : (∫ q : Z[k], ‖q.2-1‖^2 ∂(ν : Measure Z[k])) ≤ b
  diff_square : (∫ q : Z[k], ‖q.1-q.2‖^2 ∂(ν : Measure Z[k])) ≤ d

set_option maxHeartbeats 4000000 in
theorem exists_crossoverConeCoupledEulerFactorReadout_secondMoment_bounds (k : ℕ) :
    ∃ r > 0, ∃ ρ > 0, ∃ C ≥ 0, ∀ {t : ℝ} (ht : 0 < t), t ≤ min 1 (ρ^2) →
      ∀ (π : ProbabilityMeasure (E[k+1] × E[k+1])),
        MemLp (Prod.fst : E[k+1] × E[k+1] → E[k+1]) 4 (π : Measure (E[k+1] × E[k+1])) →
        MemLp (Prod.snd : E[k+1] × E[k+1] → E[k+1]) 4 (π : Measure (E[k+1] × E[k+1])) →
      let Q := (π : Measure (E[k+1] × E[k+1]))
      let R := crossoverConeCoupledEulerFactorReadout k r ht
      let S := 1+(∫ q : E[k+1] × E[k+1], ‖q.1‖^4 ∂Q)+(∫ q : E[k+1] × E[k+1], ‖q.2‖^4 ∂Q)
      CrossoverConeFactorDisplacementSecondMoments (π.map R)
        (8*t*(∫ q : E[k+1] × E[k+1], ‖q.1‖^2 ∂Q)+C*t^2*S)
        (8*t*(∫ q : E[k+1] × E[k+1], ‖q.2‖^2 ∂Q)+C*t^2*S)
        (8*t*(∫ q : E[k+1] × E[k+1], ‖q.1-q.2‖^2 ∂Q)+C*t^2*S) := by
  obtain ⟨r,hr,ρ,hρ,B,hB,hFactor⟩ := exists_sq_norm_crossoverConeCoupledEulerFactorReadout_le_gram k
  obtain ⟨A,hA,hGram⟩ := exists_norm_crossoverConeCoupledEulerFactorReadout_gram_le k hr
  let D := 8*A^2+B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨r,hr,ρ,hρ,3*D,by positivity,?_⟩
  intro t ht ht₁ π hπ₁ hπ₂ Q R S
  let Y (q : E[k+1] × E[k+1]) := 1+‖q.1‖^2+‖q.2‖^2
  have hR : Measurable R := measurable_crossoverConeCoupledEulerFactorReadout k r ht
  have hF := measurable_crossoverConeFrobeniusCoordinates (k+1)
  obtain ⟨hY,hYmom⟩ := memLp_and_integral_one_add_norm_sq_pair_le Q Prod.fst Prod.snd hπ₁ hπ₂
  have hYmoment : (∫ q, (Y q)^2 ∂Q) ≤ 3*S := by
    simpa only [Y,S,probReal_univ] using hYmom
  have hUpgrade (q : E[k+1] × E[k+1]) (d g x : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) (hg : 0 ≤ g)
      (h₁ : g ≤ Real.sqrt t*x+(t*A)*Y q) (h₂ : d^2 ≤ 4*g^2+B*t^2*‖q.2‖^4) :
      d^2 ≤ (8*t)*x^2+(D*t^2)*(Y q)^2 := by
    have hG := pow_le_pow_left₀ hg h₁ 2
    have hS := sq_nonneg (Real.sqrt t*x-t*A*Y q)
    have hSq : 4*g^2 ≤ 8*t*x^2+8*A^2*t^2*(Y q)^2 := by
      have htSq : (Real.sqrt t*x)^2 = t*x^2 := by rw [mul_pow,Real.sq_sqrt ht.le]
      have hR' : ((t*A)*Y q)^2 = t^2*A^2*(Y q)^2 := by ring
      nlinarith only [hG,hS,htSq,hR']
    have hY' : ‖q.2‖^2 ≤ Y q := by
      unfold Y
      linarith only [sq_nonneg ‖q.1‖]
    have hY₂ := pow_le_pow_left₀ (sq_nonneg _) hY' 2
    have hTail : B*t^2*‖q.2‖^4 ≤ B*t^2*(Y q)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (show ‖q.2‖^4 = (‖q.2‖^2)^2 by ring).le.trans hY₂
    unfold D
    linarith only [h₂,hSq,hTail]
  have hReadout (g : Z[k+1] → M[k+1]) (hg : Measurable g)
      (X : E[k+1] × E[k+1] → E[k+1]) (hx : MemLp X 2 Q)
      (hh : ∀ q, ‖g (R q)‖^2 ≤ (8*t)*‖X q‖^2+(D*t^2)*(Y q)^2) :
      MemLp (fun p ↦ crossoverConeFrobeniusCoordinates (k+1) (g p)) 2
        (π.map R : Measure Z[k+1]) ∧
      (∫ p : Z[k+1], ‖g p‖^2 ∂(π.map R : Measure Z[k+1])) ≤
        8*t*(∫ q, ‖X q‖^2 ∂Q)+(3*D)*t^2*S := by
    let K := crossoverConeFrobeniusCoordinates (k+1)
    have hFm : Measurable (fun p ↦ K (g p)) := hF.comp hg
    have hXI : Integrable (fun q ↦ ‖X q‖^2) Q := hx.integrable_norm_pow (by decide)
    have hYI : Integrable (fun q ↦ (Y q)^2) Q :=
      (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY
    have hDom : Integrable (fun q ↦ (8*t)*‖X q‖^2 + (D*t^2)*(Y q)^2) Q :=
      (hXI.const_mul _).add (hYI.const_mul _)
    have hZ : Integrable (fun q ↦ ‖K (g (R q))‖^2) Q :=
      hDom.mono' ((hFm.comp hR).aestronglyMeasurable.norm.pow 2)
        (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (sq_nonneg _),K.norm_map]; exact hh q)
    have hLP : MemLp (fun q ↦ K (g (R q))) 2 Q :=
      (memLp_two_iff_integrable_sq_norm (hFm.comp hR).aestronglyMeasurable).mpr hZ
    simp only [ProbabilityMeasure.toMeasure_map]
    refine ⟨(memLp_map_measure_iff hFm.aestronglyMeasurable hR.aemeasurable).mpr hLP,?_⟩
    have hNorm : Measurable (fun p : Z[k+1] ↦ ‖g p‖^2) :=
      ((measurable_norm_crossoverConeFrobenius (k+1)).comp hg).pow_const 2
    rw [integral_map hR.aemeasurable hNorm.aestronglyMeasurable]
    have hInt : Integrable (fun q ↦ ‖g (R q)‖^2) Q := by
      simpa only [K.norm_map] using hZ
    refine (integral_mono hInt hDom hh).trans ?_
    rw [integral_add (hXI.const_mul _) (hYI.const_mul _),integral_const_mul,integral_const_mul]
    have hBnd := mul_le_mul_of_nonneg_left hYmoment (show 0 ≤ D*t^2 by positivity)
    nlinarith only [hBnd]
  have hA' (q : E[k+1] × E[k+1]) : ‖(R q).1-1‖^2 ≤ (8*t)*‖q.1‖^2 + (D*t^2)*(Y q)^2 := by
    apply hUpgrade q _ ‖crossoverConeGramReadout (R q).1-1‖ ‖q.1‖
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hGram ht q).1
    exact (hFactor ht ht₁ q).1.trans (le_add_of_nonneg_right (by positivity))
  have hB' (q : E[k+1] × E[k+1]) : ‖(R q).2-1‖^2 ≤ (8*t)*‖q.2‖^2 + (D*t^2)*(Y q)^2 :=
    hUpgrade q _ ‖crossoverConeGramReadout (R q).2-1‖ ‖q.2‖
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hGram ht q).2.1 (hFactor ht ht₁ q).2.1
  have hD' (q : E[k+1] × E[k+1]) : ‖(R q).1-(R q).2‖^2 ≤
      (8*t)*‖q.1-q.2‖^2 + (D*t^2)*(Y q)^2 :=
    hUpgrade q _ ‖crossoverConeGramReadout (R q).1-crossoverConeGramReadout (R q).2‖ ‖q.1-q.2‖
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hGram ht q).2.2 (hFactor ht ht₁ q).2.2
  have hL : Measurable (fun q : Z[k+1] ↦ q.1-1) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_fst.eval_matrix.sub_const _
  have hR' : Measurable (fun q : Z[k+1] ↦ q.2-1) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_snd.eval_matrix.sub_const _
  have hDmeas : Measurable (fun q : Z[k+1] ↦ q.1-q.2) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_fst.eval_matrix.sub measurable_snd.eval_matrix
  obtain ⟨hL₁,hL₂⟩ := hReadout _ hL Prod.fst (hπ₁.mono_exponent (by norm_num)) hA'
  obtain ⟨hR₁,hR₂⟩ := hReadout _ hR' Prod.snd (hπ₂.mono_exponent (by norm_num)) hB'
  obtain ⟨hD₁,hD₂⟩ := hReadout _ hDmeas (fun q ↦ q.1-q.2) ((hπ₁.sub hπ₂).mono_exponent (by norm_num)) hD'
  exact ⟨hL₁,hR₁,hD₁,hL₂,hR₂,hD₂⟩

end NHBandPoisson
