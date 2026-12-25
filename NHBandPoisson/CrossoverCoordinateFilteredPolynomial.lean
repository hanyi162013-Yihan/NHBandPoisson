module

public import NHBandPoisson.CrossoverCoordinateMonomialVariance
public import NHBandPoisson.CrossoverScalarWickFilter

/-! Local polynomials of filtered Gaussian vectors inherit summable
covariances with constants controlled by the filter's absolute sum. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {d : ℕ}
local notation "μ" => Measure.pi (fun _ : J×I ↦ gaussianReal 0 1)

def crossoverFilteredCoordinate (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ)
    (x : J×I→ℝ) (i : J) (u : I) : ℝ :=
  crossoverFilteredInnovation e T w (fun j ↦ x (j,u)) i

def crossoverFilteredCoordinateMonomialMean (e : Equiv.Perm J) (T : Finset ℕ)
    (w : ℕ→ℝ) (a : Fin d→ℕ) (u : Fin d→I) (i : J) : ℝ :=
  ∑ j : Fin d→T,(∏ k,w (j k).val)*crossoverInnovationMonomialMean
    (fun k ↦ ((e^((j k).val+a k)) i,u k))

def crossoverCenteredFilteredCoordinateMonomial (e : Equiv.Perm J) (T : Finset ℕ)
    (w : ℕ→ℝ) (a : Fin d→ℕ) (u : Fin d→I) (i : J) (x : J×I→ℝ) : ℝ :=
  ∑ j : Fin d→T,(∏ k,w (j k).val)*
    crossoverCoordinateCenteredMonomial e (fun k ↦ (j k).val+a k) u i x

theorem crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ) (a : Fin d→ℕ) (u : Fin d→I)
    (i : J) (x : J×I→ℝ) :
    crossoverCenteredFilteredCoordinateMonomial e T w a u i x =
      (∏ k,crossoverFilteredCoordinate e T w x ((e^(a k)) i) (u k))-
        crossoverFilteredCoordinateMonomialMean e T w a u i := by
  have h (k : Fin d) : crossoverFilteredCoordinate e T w x ((e^(a k)) i) (u k) =
      ∑ j : T,w j.val*x ((e^(j.val+a k)) i,u k) := by
    unfold crossoverFilteredCoordinate crossoverFilteredInnovation
    rw [← Finset.sum_coe_sort (s:=T) (f:=fun j ↦ w j*x ((e^j) ((e^(a k)) i),u k))]
    simp only [pow_add,Equiv.Perm.mul_apply]
  simp_rw [h]
  rw [Fintype.prod_sum]
  unfold crossoverCenteredFilteredCoordinateMonomial crossoverFilteredCoordinateMonomialMean
  simp only [crossoverCoordinateCenteredMonomial,crossoverCenteredInnovationMonomial,
    mul_sub,Finset.sum_sub_distrib,Finset.prod_mul_distrib,crossoverInnovationMonomial_eq_prod]

theorem crossoverFilteredCoordinateMonomial_eq_innovation_sum
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ) (a : Fin d→ℕ) (u : Fin d→I)
    (i : J) (x : J×I→ℝ) :
    (∏ k,crossoverFilteredCoordinate e T w x ((e^(a k)) i) (u k)) =
      ∑ j : Fin d→T,(∏ k,w (j k).val)*crossoverInnovationMonomial
        (fun k ↦ ((e^((j k).val+a k)) i,u k)) x := by
  have h := crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean e T w a u i x
  unfold crossoverCenteredFilteredCoordinateMonomial crossoverFilteredCoordinateMonomialMean at h
  simp only [crossoverCoordinateCenteredMonomial,crossoverCenteredInnovationMonomial,
    mul_sub,Finset.sum_sub_distrib] at h
  linarith only [h]

theorem integrable_crossoverFilteredCoordinateMonomial
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ) (a : Fin d→ℕ) (u : Fin d→I) (i : J) :
    Integrable (fun x : J×I→ℝ ↦ ∏ k,crossoverFilteredCoordinate e T w x ((e^(a k)) i) (u k)) μ := by
  simp_rw [crossoverFilteredCoordinateMonomial_eq_innovation_sum]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_crossoverInnovationMonomial _).const_mul _

theorem integral_crossoverFilteredCoordinateMonomial_eq_mean
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ) (a : Fin d→ℕ) (u : Fin d→I) (i : J) :
    (∫ x : J×I→ℝ,∏ k,crossoverFilteredCoordinate e T w x ((e^(a k)) i) (u k) ∂μ) =
      crossoverFilteredCoordinateMonomialMean e T w a u i := by
  simp_rw [crossoverFilteredCoordinateMonomial_eq_innovation_sum]
  rw [integral_finsetSum _ (fun j _ ↦ (integrable_crossoverInnovationMonomial _).const_mul _)]
  simp only [integral_const_mul,integral_crossoverInnovationMonomial,crossoverFilteredCoordinateMonomialMean]

set_option maxHeartbeats 3500000 in
theorem integral_sq_crossoverCenteredFilteredCoordinatePolynomialSum_le {K : Type*}
    (B : Finset K) (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ)
    (a : K→Fin d→ℕ) (u : K→Fin d→I) (c : K→ℝ) (S : Finset J) :
    (∫ x : J×I→ℝ,(∑ k∈B,c k*(∑ i∈S,crossoverCenteredFilteredCoordinateMonomial e T w (a k) (u k) i x))^2
      ∂μ)≤(S.card:ℝ)*crossoverCyclicMonomialVarianceBound d*((∑ k∈B,|c k|)*(∑ j∈T,|w j|)^d)^2 := by
  let a' (k : K×(Fin d→T)) (j : Fin d) := (k.2 j).val+a k.1 j
  let u' (k : K×(Fin d→T)) := u k.1
  let c' (k : K×(Fin d→T)) := c k.1*∏ j,w (k.2 j).val
  let U : Finset (K×(Fin d→T)) := B ×ˢ Finset.univ
  have hSum (x : J×I→ℝ) :
      (∑ k∈B,c k*(∑ i∈S,crossoverCenteredFilteredCoordinateMonomial e T w (a k) (u k) i x)) =
        ∑ k∈U,c' k*(∑ i∈S,crossoverCoordinateCenteredMonomial e (a' k) (u' k) i x) := by
    unfold U crossoverCenteredFilteredCoordinateMonomial
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    simp only [c',a',u',Finset.mul_sum,mul_assoc]
  have hC : (∑ k∈U,|c' k|)=(∑ k∈B,|c k|)*(∑ j∈T,|w j|)^d := by
    unfold U c'
    simp only [Finset.sum_product,abs_mul,Finset.abs_prod,← Finset.mul_sum]
    have hW : (∑ j : Fin d→T,∏ k,|w (j k).val|)=(∑ j∈T,|w j|)^d := by
      rw [← Fintype.prod_sum (fun (_ : Fin d) (j : T) ↦ |w j.val|),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Finset.sum_coe_sort (s:=T) (f:=fun j ↦ |w j|)]
    rw [hW,Finset.sum_mul]
  simp_rw [hSum]
  have h := integral_sq_crossoverCoordinateMonomialSum_le U e a' u' c' S
  rwa [hC] at h

end NHBandPoisson
