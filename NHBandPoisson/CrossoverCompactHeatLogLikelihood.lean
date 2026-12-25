module

public import NHBandPoisson.CrossoverCompactHeatTrace
public import NHBandPoisson.GinibreAngularHeatDensityRatio

/-! The exact compact likelihood uses a heat logarithm whose
second-order correction can be summed uniformly over the ring. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactHeatQuadratic (X : M) : ℝ :=
  ((k:ℝ)*ginibreHilbertSchmidtSq X-(X.trace.re)^2)/24

def crossoverCompactHeatTimeCoefficient (k : ℕ) : ℝ :=
  (k:ℝ)*((k:ℝ)^2-1)/24

theorem exists_ginibreAngularHeatLogRatio_correction (k : ℕ) :
    ∃ t₀ ε A B : ℝ, 0<t₀ ∧ 0<ε ∧ 0<A ∧ 0<B ∧
      ∀ t : ℝ, 0<t → t≤t₀ → ∀ X : Matrix (Fin k) (Fin k) ℂ,
        X.IsHermitian → ginibreHilbertSchmidtSq X<ε →
        ∀ u : ComplexUnitary (Fin k), u.val=ginibreMatrixExponential (Complex.I • X) →
        0<ginibreUnitaryHeatReal k t u ∧
        |ginibreAngularHeatLogRatio k t X u-
          (t*crossoverCompactHeatTimeCoefficient k+crossoverCompactHeatQuadratic X)| ≤
          A*Real.exp (-1/(2*t))+B*(ginibreHilbertSchmidtSq X)^2 := by
  obtain ⟨T,A,hT,hA,hAngle⟩ := exists_ginibreHeatAngleReadout_log_correction k
  let δ := ginibreHeatChartRadius k
  let C := Real.exp (1/2)+1/2
  let B := C*(Fintype.card (FlagLowerEntry k):ℝ)+1
  have hδ : 0<δ := ginibreHeatChartRadius_pos k
  refine ⟨T,δ^2,A,B,hT,sq_pos_of_pos hδ,hA,by unfold B C; positivity,?_⟩
  intro t ht htT X hX hSq u hu
  let θ := hX.eigenvalues
  let V := ginibreHilbertSchmidtSq X
  have hV : V=∑ i : Fin k, (θ i)^2 := ginibreHilbertSchmidtSq_hermitian_eigenvalues X hX
  have hV₀ : 0≤V := hV.symm ▸ Finset.sum_nonneg (fun i _ ↦ sq_nonneg (θ i))
  have hθ (i : Fin k) : |θ i|≤Real.sqrt V := by
    apply (Real.le_sqrt (abs_nonneg _) hV₀).mpr
    rw [sq_abs,hV]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i)
  have hθδ (i : Fin k) : |θ i|<δ := (hθ i).trans_lt
    ((Real.sqrt_lt' hδ).mpr hSq)
  have hK : ginibreUnitaryHeatReal k t u = (ginibreHeatAngleReadout t θ).re := by
    unfold ginibreUnitaryHeatReal ginibreHeatAngleReadout
    rw [ginibreHermitian_exp_eq_unitary_angle_orbit X hX u hu,ginibreUnitarySpectralHeat_conj t ht]
  obtain ⟨hPos,hErr⟩ := hAngle t θ ht htT hθδ
  have hPref : 0<ginibreHeatGaussianPrefactor k t*ginibreHeatDiagonalGaussian t θ :=
    mul_pos (ginibreHeatGaussianPrefactor_pos k t ht) (Real.exp_pos _)
  refine ⟨hK.symm ▸ (div_pos_iff_of_pos_right hPref).mp hPos,?_⟩
  have hQ : crossoverCompactRootQuadratic θ=crossoverCompactHeatQuadratic X :=
    crossoverCompactRootQuadratic_eq_hermitian k X hX
  have hTime : t*ginibreWeylZeroEnergy k/2 = t*crossoverCompactHeatTimeCoefficient k := by
    rw [ginibreWeylZeroEnergy_eq_rank,crossoverCompactHeatTimeCoefficient]
    ring
  rw [hTime,hQ] at hErr
  have hLog : ginibreAngularHeatLogRatio k t X u = Real.log ((ginibreHeatAngleReadout t θ).re/
      (ginibreHeatGaussianPrefactor k t*ginibreHeatDiagonalGaussian t θ)) := by
    rw [ginibreAngularHeatLogRatio,hK,ginibreHeatDiagonalGaussian]
    change Real.log ((ginibreHeatAngleReadout t θ).re/
      (ginibreHeatGaussianPrefactor k t*Real.exp (-V/(2*t))))=_
    rw [hV]
  rw [hLog]
  refine hErr.trans (add_le_add (le_refl _) ?_)
  have hSum : (∑ p : FlagLowerEntry k, ((θ p.1-θ p.2.val)/2)^4) ≤
      (Fintype.card (FlagLowerEntry k):ℝ)*V^2 := by
    calc
      _ ≤ ∑ _p : FlagLowerEntry k,V^2 := by
        apply Finset.sum_le_sum
        intro p _
        have hp : |(θ p.1-θ p.2.val)/2|≤Real.sqrt V := by
          rw [abs_div,show |(2:ℝ)|=2 by norm_num]
          exact (div_le_iff₀ zero_lt_two).mpr ((abs_sub _ _).trans
            (by linarith only [hθ p.1,hθ p.2.val]))
        have hPow := pow_le_pow_left₀ (abs_nonneg _) hp 4
        rw [← abs_pow,abs_of_nonneg (by positivity),show (4:ℕ)=2*2 from rfl,
          pow_mul (Real.sqrt V),Real.sq_sqrt hV₀] at hPow
        exact hPow
      _ = _ := by simp
  calc
    _ ≤ C*((Fintype.card (FlagLowerEntry k):ℝ)*V^2) :=
      mul_le_mul_of_nonneg_left hSum (by unfold C; positivity)
    _ ≤ B*V^2 := by dsimp only [B]; nlinarith only [sq_nonneg V]

theorem exists_sum_ginibreAngularHeatLogRatio_correction (k : ℕ) :
    ∃ t₀ ε A B : ℝ, 0<t₀ ∧ 0<ε ∧ 0<A ∧ 0<B ∧
      ∀ t : ℝ, 0<t → t≤t₀ → ∀ l : ℕ, ∀ X : Fin l→Matrix (Fin k) (Fin k) ℂ,
        ∀ u : Fin l → ComplexUnitary (Fin k),
        (∀ i, (X i).IsHermitian ∧ ginibreHilbertSchmidtSq (X i)<ε ∧
          (u i).val=ginibreMatrixExponential (Complex.I • X i)) →
        (∀ i, 0<ginibreUnitaryHeatReal k t (u i)) ∧
        |(∑ i,ginibreAngularHeatLogRatio k t (X i) (u i))-
          ((l:ℝ)*t*crossoverCompactHeatTimeCoefficient k+∑ i,crossoverCompactHeatQuadratic (X i))|≤
          A*(l:ℝ)*Real.exp (-1/(2*t))+B*∑ i,(ginibreHilbertSchmidtSq (X i))^2 := by
  obtain ⟨T,ε,A,B,hT,hε,hA,hB,H⟩ := exists_ginibreAngularHeatLogRatio_correction k
  refine ⟨T,ε,A,B,hT,hε,hA,hB,fun t ht htT l X u h ↦ ?_⟩
  have HC (i : Fin l) := H t ht htT (X i) (h i).1 (h i).2.1 (u i) (h i).2.2
  refine ⟨fun i ↦ (HC i).1,?_⟩
  have hConst : (l:ℝ)*t*crossoverCompactHeatTimeCoefficient k =
      ∑ _i : Fin l,t*crossoverCompactHeatTimeCoefficient k := by
    simp [mul_assoc]
  rw [hConst,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |ginibreAngularHeatLogRatio k t (X i) (u i)-
        (t*crossoverCompactHeatTimeCoefficient k+crossoverCompactHeatQuadratic (X i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (A*Real.exp (-1/(2*t))+B*(ginibreHilbertSchmidtSq (X i))^2) :=
      Finset.sum_le_sum fun i _ ↦ (HC i).2
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Finset.mul_sum]
      ring

end NHBandPoisson
