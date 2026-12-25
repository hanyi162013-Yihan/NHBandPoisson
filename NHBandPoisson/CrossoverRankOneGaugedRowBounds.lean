module

public import NHBandPoisson.CrossoverRankOneLocalCoefficients
public import NHBandPoisson.CrossoverDefectDeterminant

/-! Absolute row bounds for the rank-one gauged operator at arbitrary
positive increments and angular phases. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "I" => (J × (Fin 1 × Fin 1))
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

private theorem norm_crossoverRankOnePhase_entry (y : ℝ) (i j : Fin 1) :
    ‖crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y:ℂ))) i j‖=1 := by
  have hij : i=j := Subsingleton.elim _ _
  simp [crossoverRankOneScalarMatrix,Matrix.one_apply,hij,Complex.norm_exp,
    Complex.mul_re]

theorem norm_entry_crossoverRankOneLocalGauged_le
    (b y : J → ℝ) (R : J → ℂ) (a : ℂ) (ha : ‖a‖ ≤ 1) (i j : I ⊕ I) :
    let s := ginibreRingAugmentedSite i
    ‖crossoverRankOneLocalGauged b y R a i j‖ ≤
      ‖R s‖ + 4*(2+Real.exp |b s|+Real.exp |b (next s)|) := by
  let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b (prev i)/2):ℂ)
  let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let V (i : J) := crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y i:ℂ)))
  let E (i : J) := 1+Real.exp |b i|
  have hE (i : J) : 0 ≤ E i := by unfold E; positivity
  have hCoef (i : J) :
      let B := (ginibreSpecialActualBlocks (g i) (h i)).map (fun A ↦ A 0 0)
      ‖B.leftMean‖≤E i ∧ ‖B.rightMean‖≤E i ∧ ‖B.topLeft‖≤E i ∧
        ‖B.topRight‖≤E i ∧ ‖B.bottomLeft‖≤E i ∧ ‖B.bottomRight‖≤E i := by
    intro B
    have h := crossoverRankOneLocalCoefficients_norm_le (Real.exp (-b (prev i)/2))
      (Real.exp (b i/2))
    have hExp : 1+(Real.exp (b i/2))^2≤E i := by
      unfold E
      rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(b i/2)=b i by norm_num; ring]
      gcongr
      exact le_abs_self _
    exact ⟨h.1.trans hExp,h.2.1.trans hExp,h.2.2.1.trans hExp,
      h.2.2.2.1.trans hExp,h.2.2.2.2.1.trans hExp,h.2.2.2.2.2.trans hExp⟩
  have hTheta (i j : J) (p q : Fin 1) : ‖ginibreRingLocalTheta g h i j p q‖≤2*E i := by
    have hp : p=0 := Subsingleton.elim _ _
    have hq : q=0 := Subsingleton.elim _ _
    subst p; subst q
    obtain ⟨hL,hR,_,_,_,_⟩ := hCoef i
    have hL' : ‖(if j=prev i then ginibreLocalSpecialThetaLeft (g i) (h i) else 0) 0 0‖≤E i := by
      split_ifs
      · exact hL
      · simpa only [Matrix.zero_apply,norm_zero] using hE i
    have hR' : ‖(if j=i then ginibreLocalSpecialThetaRight (g i) (h i) else 0) 0 0‖≤E i := by
      split_ifs
      · exact hR
      · simpa only [Matrix.zero_apply,norm_zero] using hE i
    unfold ginibreRingLocalTheta
    rw [Matrix.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add hL' hR').trans_eq (by ring))
  have hNormV (i : J) (p q : Fin 1) : ‖V i p q‖=1 := norm_crossoverRankOnePhase_entry _ _ _
  have hOne (p q : Fin 1) : ‖(1:M) p q‖=1 := by
    simp [Matrix.one_apply,Subsingleton.elim p q]
  let B (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
  have hEdge (i j : I) :
      ‖crossoverLocalGaugedEdgeMatrix g h V i j‖ ≤ 2*(E i.1+E (next i.1)) := by
    rcases i with ⟨i,p,s⟩
    rcases j with ⟨j,q,t⟩
    have hp : p=0 := Subsingleton.elim _ _
    have hq : q=0 := Subsingleton.elim _ _
    subst p; subst q
    have hLL : ‖B (next i) (.inl 0) (.inl 0)‖ ≤ E (next i) := (hCoef (next i)).2.2.1
    have hLR : ‖B (next i) (.inl 0) (.inr 0)‖ ≤ E (next i) := (hCoef (next i)).2.2.2.1
    have hRL : ‖B i (.inr 0) (.inl 0)‖ ≤ E i := (hCoef i).2.2.2.2.1
    have hRR : ‖B i (.inr 0) (.inr 0)‖ ≤ E i := (hCoef i).2.2.2.2.2
    let U₀ := if i=j then B (next i) (.inl 0) (.inl 0)*V i s t+B i (.inr 0) (.inr 0)*(1:M) s t else 0
    let U₁ := if j=next i then B j (.inl 0) (.inr 0)*V i s t else 0
    let U₂ := if j=prev i then B i (.inr 0) (.inl 0)*(1:M) s t else 0
    have hU₀ : ‖U₀‖ ≤ E (next i)+E i := by
      unfold U₀
      split_ifs
      · refine (norm_add_le _ _).trans ?_
        simpa only [norm_mul,hNormV,hOne,mul_one] using add_le_add hLL hRR
      · simpa only [norm_zero] using add_nonneg (hE _) (hE _)
    have hU₁ : ‖U₁‖≤E (next i) := by
      unfold U₁
      split_ifs with hj
      · simpa only [hj,norm_mul,hNormV,mul_one] using hLR
      · simpa only [norm_zero] using hE (next i)
    have hU₂ : ‖U₂‖≤E i := by
      unfold U₂
      split_ifs
      · simpa only [norm_mul,hOne,mul_one] using hRL
      · simpa only [norm_zero] using hE i
    change ‖U₀+U₁+U₂‖≤_
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hU₀ hU₁)) hU₂).trans_eq (by ring))
  have hL (i : J) : ‖R i‖+4*(E i+E (next i)) =
      ‖R i‖+4*(2+Real.exp |b i|+Real.exp |b (next i)|) := by unfold E; ring
  cases i with
  | inl i =>
      change ‖crossoverLocalGaugedAugmented g h (fun i ↦ crossoverRankOneScalarMatrix (R i)) V a
        (.inl i) j‖ ≤ ‖R i.1‖+4*(2+Real.exp |b i.1|+Real.exp |b (next i.1)|)
      rw [← hL]
      cases j with
      | inl j =>
          simp only [crossoverLocalGaugedAugmented]
          split_ifs
          · have h₀ : i.2.2=j.2.2 := Subsingleton.elim _ _
            simp only [crossoverRankOneScalarMatrix,Matrix.smul_apply,Matrix.one_apply,h₀,
              ite_true,smul_eq_mul,mul_one]
            exact le_add_of_nonneg_right (by positivity)
          · rw [norm_zero]
            positivity
      | inr j =>
          simp only [crossoverLocalGaugedAugmented,norm_mul,hOne,mul_one]
          exact (mul_le_mul ha (hTheta _ _ _ _) (norm_nonneg _) (by norm_num)).trans
            (by linarith only [hE i.1,hE (next i.1),norm_nonneg (R i.1)])
  | inr i =>
      change ‖crossoverLocalGaugedAugmented g h (fun i ↦ crossoverRankOneScalarMatrix (R i)) V a
        (.inr i) j‖ ≤ ‖R i.1‖+4*(2+Real.exp |b i.1|+Real.exp |b (next i.1)|)
      rw [← hL]
      cases j with
      | inl j =>
          have hV : ‖(if i.1=j.1 then (1:M) else V i.1) i.2.2 j.2.2‖=1 := by
            split_ifs <;> simp only [hOne,hNormV]
          simp only [crossoverLocalGaugedAugmented,norm_mul,norm_neg,norm_star,hV,mul_one]
          by_cases h₀ : j.1=i.1
          · rw [h₀]
            exact (mul_le_mul ha (hTheta _ _ _ _) (norm_nonneg _) (by norm_num)).trans
              (by linarith only [hE i.1,hE (next i.1),norm_nonneg (R i.1)])
          · by_cases h₁ : j.1=next i.1
            · rw [h₁]
              exact (mul_le_mul ha (hTheta _ _ _ _) (norm_nonneg _) (by norm_num)).trans
                (by linarith only [hE i.1,hE (next i.1),norm_nonneg (R i.1)])
            · have hp : i.1 ≠ prev j.1 := fun h ↦ h₁ ((Equiv.eq_symm_apply _).mp h).symm
              simp only [ginibreRingLocalTheta,hp,Ne.symm h₀,ite_false,add_zero,Matrix.zero_apply,
                norm_zero,mul_zero]
              positivity
      | inr j =>
          exact (hEdge i j).trans (by linarith only [hE i.1,hE (next i.1),norm_nonneg (R i.1)])

end NHBandPoisson
