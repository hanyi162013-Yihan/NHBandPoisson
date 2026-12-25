module

public import NHBandPoisson.GinibreAngularLogExpansion
public import NHBandPoisson.GinibreAngularMatrixQuadratic
public import NHBandPoisson.GinibreAngularMixedCubicBounds
public import NHBandPoisson.GinibreAngularTracePhase

/-! Summing the ordinary site logarithms removes the linear term.
The real quadratic and the imaginary cubic remain with a quartic error. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreOrdinaryAngularLog (q : ℝ) (X Y : M) : ℂ :=
  let Γ := (1:M)+ginibreAngularExponentialDeviation X Y
  Complex.log Γ.det+(q:ℂ)*(Γ⁻¹-1).trace

theorem ginibreHilbertSchmidtSq_le_operator (X : M) :
    ginibreHilbertSchmidtSq X≤(k:ℝ)^2*‖X‖^2 := by
  rw [ginibreHilbertSchmidtSq_eq_sum]
  calc
    _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, ‖X‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_ginibreMatrixOperatorNorm X i j) 2
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem trace_pow_two_ginibreHermitian_eq_hilbertSchmidt (X : M) (hX : X.IsHermitian) :
    (X^2).trace=(ginibreHilbertSchmidtSq X:ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,ginibreHilbertSchmidtSq,hX.eq,pow_two]
  · rw [Complex.ofReal_im]
    exact ginibreHermitian_trace_im_eq_zero _ (hX.pow 2)

theorem sum_ginibreAngularLogQuadratic_eq_incrementSq_real
    {J : Type*} [Fintype J] (p : J ≃ J) (ξ : J → M) (hξ : ∀ i, (ξ i).IsHermitian)
    (q : ℝ) (hq : 0≤q) (hq₁ : q<1) :
    let β₀ := ginibreAngularIncrementWeight q
    let β₁ := 1-β₀
    (∑ i, ginibreAngularLogQuadratic q (ξ (p i)) (ξ i)) =
      ((-((1-q)/3)*(∑ i, ginibreHilbertSchmidtSq (β₀ • ξ (p i)+β₁ • ξ i)):ℝ):ℂ) := by
  intro β₀ β₁
  have h := sum_ginibreAngularLogQuadratic_eq_incrementTrace p ξ q hq hq₁
  have hEq (i : J) : (((β₀:ℂ) • ξ (p i)+(β₁:ℂ) • ξ i)^2).trace =
      (ginibreHilbertSchmidtSq (β₀ • ξ (p i)+β₁ • ξ i):ℂ) := by
    have hZ : (β₀ • ξ (p i)+β₁ • ξ i : M).IsHermitian :=
      ((hξ (p i)).smul (IsSelfAdjoint.all β₀)).add ((hξ i).smul (IsSelfAdjoint.all β₁))
    exact trace_pow_two_ginibreHermitian_eq_hilbertSchmidt _ hZ
  change (∑ i, ginibreAngularLogQuadratic q (ξ (p i)) (ξ i)) =
    -((1-(q:ℂ))/3) * ∑ i, (((β₀:ℂ) • ξ (p i)+(β₁:ℂ) • ξ i)^2).trace at h
  simp_rw [hEq] at h
  push_cast
  exact h

theorem exists_norm_ginibreSummedOrdinaryAngularLog_remainder (k₀ : ℕ) (hk : 0<k₀) :
    ∃ δ C : ℝ, 0<δ ∧ δ≤1 ∧ 0<C ∧ ∀ {J : Type} [Fintype J] (p : J ≃ J)
      (ξ : J → Matrix (Fin k₀) (Fin k₀) ℂ), (∀ i, (ξ i).IsHermitian ∧ ‖ξ i‖≤δ) →
      ∀ (q : ℝ), 0≤q → q<1 →
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let Q : ℝ := -((1-q)/3)*(∑ i, ginibreHilbertSchmidtSq (β₀ • ξ (p i)+β₁ • ξ i))
      let Φ : ℝ := ∑ i, (ginibreAngularLogCubic q (ξ (p i)) (ξ i)).im
      ‖(∑ i, ginibreOrdinaryAngularLog q (ξ (p i)) (ξ i)) - ((Q:ℂ)+Complex.I*(Φ:ℂ))‖≤
        C*∑ i, ‖ξ i‖^4 := by
  obtain ⟨d,hd,B,hB,hExp⟩ := exists_norm_ginibreAngularLogExpansion_le hk
  let δ := min d 1
  refine ⟨δ,2*B,lt_min hd zero_lt_one,min_le_right _ _,by positivity,?_⟩
  intro J _ p ξ hξ q hq hq₁ β₀ β₁ Q Φ
  let A (i : J) := ginibreOrdinaryAngularLog q (ξ (p i)) (ξ i)
  let L (i : J) := ginibreAngularLogLinear q (ξ (p i)) (ξ i)
  let T (i : J) := ginibreAngularLogQuadratic q (ξ (p i)) (ξ i)
  let C (i : J) := ginibreAngularLogCubic q (ξ (p i)) (ξ i)
  have hL : (∑ i, L i)=0 := sum_ginibreAngularLogLinear_eq_zero p q ξ
  have hQ : (∑ i, T i)=(Q:ℂ) :=
    sum_ginibreAngularLogQuadratic_eq_incrementSq_real p ξ (fun i ↦ (hξ i).1) q hq hq₁
  have hC : (∑ i, C i)=Complex.I*(Φ:ℂ) := by
    unfold C Φ
    rw [Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    exact fun i _ ↦ ginibreAngularLogCubic_eq_imaginary q _ _ (hξ (p i)).1 (hξ i).1
  have hF : (∑ i, A i)-((Q:ℂ)+Complex.I*(Φ:ℂ)) =
      ∑ i, (A i-(L i+T i+C i)) := by
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,hL,hQ,hC,zero_add]
  change ‖(∑ i, A i)-((Q:ℂ)+Complex.I*(Φ:ℂ))‖≤_
  rw [hF]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, B*(‖ξ (p i)‖^4+‖ξ i‖^4) := by
      apply Finset.sum_le_sum
      intro i _
      let r := max ‖ξ (p i)‖ ‖ξ i‖
      have hr : 0≤r := (norm_nonneg _).trans (le_max_left _ _)
      have hrd : r≤d := (max_le (hξ _).2 (hξ _).2).trans (min_le_left _ _)
      have hPower : r^4≤‖ξ (p i)‖^4+‖ξ i‖^4 := by
        rcases le_total ‖ξ (p i)‖ ‖ξ i‖ with hh | hh
        · unfold r
          rw [max_eq_right hh]
          exact le_add_of_nonneg_left (by positivity)
        · unfold r
          rw [max_eq_left hh]
          exact le_add_of_nonneg_right (by positivity)
      exact (hExp _ _ r hr hrd (le_max_left _ _) (le_max_right _ _) q hq hq₁.le).trans
        (mul_le_mul_of_nonneg_left hPower hB.le)
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,p.sum_comp (fun i ↦ ‖ξ i‖^4)]
      ring

end NHBandPoisson
