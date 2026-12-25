module

public import NHBandPoisson.CrossoverConeSpectralMetric
public import NHBandPoisson.CrossoverCholeskyRightVolume
public import NHBandPoisson.CrossoverCholeskySequentialReturn

/-! Congruence preserves the cone metric. In sequential Cholesky
coordinates the diagonal logarithmic volume derivative gives the
drift used in the free row law. -/

@[expose] public noncomputable section

open Function Matrix

namespace NHBandPoisson

def crossoverConeMetricPairing {I : Type*} [DecidableEq I] [Fintype I]
    (P A B : Matrix I I ℂ) : ℝ := (Matrix.trace ((P⁻¹*A)*(P⁻¹*B))).re

theorem crossoverConeMetricPairing_congruence {I : Type*} [DecidableEq I] [Fintype I]
    (P A B J : Matrix I I ℂ) (hJ : IsUnit J.det) :
    crossoverConeMetricPairing (J*P*Jᴴ) (J*A*Jᴴ) (J*B*Jᴴ)=crossoverConeMetricPairing P A B := by
  let R := Jᴴ
  have hR : IsUnit R.det := by
    change IsUnit Jᴴ.det
    rw [Matrix.det_conjTranspose]
    exact hJ.star
  have hInv (V : Matrix I I ℂ) : (J*P*R)⁻¹*(J*V*R)=R⁻¹*(P⁻¹*V)*R := by
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
    calc
      _ = R⁻¹*(P⁻¹*((J⁻¹*J)*V))*R := by noncomm_ring
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hJ,Matrix.one_mul]
  unfold crossoverConeMetricPairing
  change (Matrix.trace (((J*P*R)⁻¹*(J*A*R))*((J*P*R)⁻¹*(J*B*R)))).re=_
  rw [hInv,hInv]
  congr 1
  calc
    _=Matrix.trace (R⁻¹*((P⁻¹*A)*(R*R⁻¹)*(P⁻¹*B))*R) := by
      congr 1
      noncomm_ring
    _=Matrix.trace (R⁻¹*((P⁻¹*A)*(P⁻¹*B))*R) := by rw [Matrix.mul_nonsing_inv _ hR,Matrix.mul_one]
    _=Matrix.trace ((P⁻¹*A)*(P⁻¹*B)) := by
      rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hR,Matrix.one_mul]

theorem crossoverConeMetricPairing_spectral {I : Type*} [DecidableEq I] [Fintype I]
    (x : I→ℝ) (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    crossoverConeMetricPairing (crossoverConeSpectralPoint x) A A=
      ∑ i,∑ j,Real.exp (-x i-x j)*Complex.normSq (A i j) := by
  unfold crossoverConeMetricPairing
  rw [trace_crossoverConeSpectralMetric x A hA,Complex.ofReal_re]

theorem crossoverConeMetricPairing_identity {I : Type*} [DecidableEq I] [Fintype I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    crossoverConeMetricPairing 1 A A=∑ i,∑ j,Complex.normSq (A i j) := by
  have hI : crossoverConeSpectralPoint (0:I→ℝ)=1 := by
    simp [crossoverConeSpectralPoint,← Matrix.diagonal_one]
  rw [← hI,crossoverConeMetricPairing_spectral _ _ hA]
  simp

def crossoverCholeskySequentialVolumeDensity {k : ℕ} (x : Fin k→ℝ) : ℝ :=
  (2:ℝ)^(k+ginibreTriangularDimension k)*(crossoverCholeskyAdjointDiagonal (-x)).det

theorem crossoverCholeskySequentialVolumeDensity_eq_right_chart {k : ℕ} (x : Fin k→ℝ) :
    crossoverCholeskySequentialVolumeDensity x=(2:ℝ)^(k+ginibreTriangularDimension k)*
      (crossoverCholeskyRightDiagonalChart x).det*crossoverCholeskyLogVolume x := by
  unfold crossoverCholeskySequentialVolumeDensity
  rw [← crossoverCholeskyLogVolume_right_diagonal_ratio (0:Fin k→ℝ) x]
  have h0 : crossoverCholeskyLogVolume (0:Fin k→ℝ)=1 := by simp [crossoverCholeskyLogVolume]
  rw [zero_add,h0,div_one,mul_assoc]

theorem crossoverCholeskySequentialVolumeDensity_eq {k : ℕ} (x : Fin k→ℝ) :
    crossoverCholeskySequentialVolumeDensity x=
      (2:ℝ)^(k+ginibreTriangularDimension k)*Real.exp (∑ i : Fin k,2*((k:ℝ)-1-2*i.val)*x i) := by
  rw [crossoverCholeskySequentialVolumeDensity,det_crossoverCholeskyAdjointDiagonal]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [ginibreWeylFrequencyCenter,Pi.neg_apply]
  ring

theorem hasDerivAt_log_crossoverCholeskySequentialVolumeDensity {k : ℕ}
    (x : Fin k→ℝ) (i : Fin k) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.log (crossoverCholeskySequentialVolumeDensity (update x i y)))
      (8*crossoverCholeskyDiagonalWeylDrift k i) t := by
  let C := (2:ℝ)^(k+ginibreTriangularDimension k)
  have hC : 0<C := by unfold C; positivity
  let c (j : Fin k) : ℝ := 2*((k:ℝ)-1-2*j.val)
  have hEq (y : ℝ) : Real.log (crossoverCholeskySequentialVolumeDensity (update x i y))=
      Real.log C+(∑ j : Fin k,c j * update x i y j) := by
    rw [crossoverCholeskySequentialVolumeDensity_eq,Real.log_mul hC.ne' (Real.exp_ne_zero _),Real.log_exp]
  have hTerm (j : Fin k) : HasDerivAt (fun y : ℝ ↦ c j*update x i y j)
      (if j=i then c i else 0) t := by
    by_cases hj : j=i
    · subst j
      simpa only [update_self,ite_true,id_eq,mul_one] using (hasDerivAt_id t).const_mul (c i)
    · simpa only [update_of_ne hj,ite_false,hj] using hasDerivAt_const t (c j*x j)
  have hSum := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ ↦ hTerm j)
  simp_rw [hEq]
  have hCoef : (∑ j : Fin k,if j=i then c i else 0)=8*crossoverCholeskyDiagonalWeylDrift k i := by
    rw [Finset.sum_eq_single i]
    · simp only [ite_true,crossoverCholeskyDiagonalWeylDrift_eq_coordinateDrift,c]
      ring
    · intro j _ hj; simp [hj]
    · simp
  exact hCoef ▸ hSum.const_add (Real.log C)

end NHBandPoisson
