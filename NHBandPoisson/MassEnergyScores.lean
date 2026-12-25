module

public import NHBandPoisson.PathScoreMargins
public import NHBandPoisson.ScoreGradient

/-! The edge scores expressed in the original positive block masses
agree with the scores in log-increment coordinates. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

private theorem bondResponse_eq_massShare_withOther (q a b c : ℝ)
    (hb : 0<b) :
    bondResponse q (a/b) (c/b)=a/(b+a+c)*(1-3*q*b/(b+a+c)) := by
  unfold bondResponse
  have h : 1+a/b+c/b=(b+a+c)/b := by rw [add_div,add_div,div_self hb.ne']
  rw [h,div_div_div_cancel_right₀ hb.ne',div_div_eq_mul_div]

noncomputable def ringMassNeighborhood {ℓ : ℕ} (μ : Fin ℓ → ℝ) (i : Fin ℓ) : ℝ :=
  μ i+μ (finRotate ℓ i)+μ ((finRotate ℓ).symm i)

noncomputable def ringMassEnergyMargin {ℓ : ℕ} (q : ℝ) (μ : Fin ℓ → ℝ) (i : Fin ℓ) : ℝ :=
  1-3*q*μ i/ringMassNeighborhood μ i

noncomputable def ringMassEnergyScore {ℓ : ℕ} (q : ℝ) (μ : Fin ℓ → ℝ) (i : Fin ℓ) : ℝ :=
  let j := finRotate ℓ i
  μ j/ringMassNeighborhood μ i*ringMassEnergyMargin q μ i-
    μ i/ringMassNeighborhood μ j*ringMassEnergyMargin q μ j

theorem periodicScore_logMassIncrements_eq_massEnergyScore {ℓ : ℕ} (q : ℝ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ i,0<μ i) (i : Fin ℓ) :
    periodicScore q (logMassIncrements (fun j ↦ Real.log (μ j))) i=ringMassEnergyScore q μ i := by
  let e := finRotate ℓ
  let y := logMassIncrements (fun j ↦ Real.log (μ j))
  have hForward (j : Fin ℓ) : Real.exp (y j)=μ (e j)/μ j := by
    unfold y logMassIncrements
    rw [Real.exp_sub,Real.exp_log (hμ _),Real.exp_log (hμ _)]
  have hBackward (j : Fin ℓ) : Real.exp (-y j)=μ j/μ (e j) := by
    unfold y logMassIncrements
    rw [neg_sub,Real.exp_sub,Real.exp_log (hμ _),Real.exp_log (hμ _)]
  change localScore q (y (e.symm i)) (y i) (y (e i))=_
  rw [localScore,hForward,hBackward,hForward,hBackward,Equiv.apply_symm_apply,
    bondResponse_eq_massShare_withOther _ _ _ _ (hμ i),
    bondResponse_eq_massShare_withOther _ _ _ _ (hμ (e i))]
  dsimp only [ringMassEnergyScore,ringMassEnergyMargin,ringMassNeighborhood]
  rw [Equiv.symm_apply_apply]
  rw [show μ (e i)+μ i+μ (e (e i))=μ (e i)+μ (e (e i))+μ i by ring]

noncomputable def openPathMassNeighborhood {n : ℕ} (μ : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  μ i + (∑ e : Fin n, if e.succ=i then μ e.castSucc else 0) +
    (∑ e : Fin n, if e.castSucc=i then μ e.succ else 0)

noncomputable def openPathMassEnergyMargin {n : ℕ}
    (q μ : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  1-3*q i*μ i/openPathMassNeighborhood μ i

noncomputable def openPathMassEnergyScore {n : ℕ}
    (q μ : Fin (n+1) → ℝ) (e : Fin n) : ℝ :=
  μ e.succ/openPathMassNeighborhood μ e.castSucc*openPathMassEnergyMargin q μ e.castSucc-
    μ e.castSucc/openPathMassNeighborhood μ e.succ*openPathMassEnergyMargin q μ e.succ

noncomputable def openPathMassLogIncrements {n : ℕ} (μ : Fin (n+1) → ℝ) (e : Fin n) : ℝ :=
  Real.log (μ e.succ)-Real.log (μ e.castSucc)

theorem openPathVertexRatio_eq_massNeighborhood {n : ℕ} (μ : Fin (n+1) → ℝ)
    (hμ : ∀ i,0<μ i) (i : Fin (n+1)) :
    openPathVertexRatio (openPathMassLogIncrements μ) i=openPathMassNeighborhood μ i/μ i := by
  classical
  unfold openPathVertexRatio openPathVertexLeft openPathVertexRight openPathMassNeighborhood
  rw [add_div,add_div,div_self (hμ i).ne',Finset.sum_div,Finset.sum_div]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro e _
    split_ifs with h
    · rw [openPathMassLogIncrements,neg_sub,Real.exp_sub,Real.exp_log (hμ _),Real.exp_log (hμ _),h]
    · rw [zero_div]
  · apply Finset.sum_congr rfl
    intro e _
    split_ifs with h
    · rw [openPathMassLogIncrements,Real.exp_sub,Real.exp_log (hμ _),Real.exp_log (hμ _),h]
    · rw [zero_div]

theorem openPathVertexMargin_eq_massEnergyMargin {n : ℕ} (q μ : Fin (n+1) → ℝ)
    (hμ : ∀ i,0<μ i) (i : Fin (n+1)) :
    openPathVertexMargin q (openPathMassLogIncrements μ) i=openPathMassEnergyMargin q μ i := by
  unfold openPathVertexMargin openPathMassEnergyMargin
  rw [openPathVertexRatio_eq_massNeighborhood μ hμ,div_div_eq_mul_div]

theorem openPathEdgeScore_eq_massEnergyScore {n : ℕ} (q μ : Fin (n+1) → ℝ)
    (hμ : ∀ i,0<μ i) (e : Fin n) :
    openPathEdgeScore q (openPathMassLogIncrements μ) e=openPathMassEnergyScore q μ e := by
  rw [openPathEdgeScore_eq_shareMargin,openPathVertexMargin_eq_massEnergyMargin q μ hμ,
    openPathVertexMargin_eq_massEnergyMargin q μ hμ]
  unfold openPathForwardShare openPathReverseShare openPathMassEnergyScore
  rw [openPathVertexRatio_eq_massNeighborhood μ hμ,openPathVertexRatio_eq_massNeighborhood μ hμ]
  unfold openPathMassLogIncrements
  rw [neg_sub,Real.exp_sub,Real.exp_sub]
  simp only [Real.exp_log (hμ _)]
  rw [div_div_div_cancel_right₀ (hμ e.castSucc).ne',div_div_div_cancel_right₀ (hμ e.succ).ne']

end NHBandPoisson
