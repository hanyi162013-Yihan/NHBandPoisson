module

public import NHBandPoisson.CrossoverSourcePositiveDefectChartQuartic
public import NHBandPoisson.CrossoverSourcePositiveDefectQuartic
public import NHBandPoisson.CrossoverPositiveDefectSectorAction

/-! The retained quartic takes its Gaussian clipped form in the precise
zero-extended coordinates used by the defect-sector completion. -/

@[expose] public noncomputable section

open Matrix WithLp
open scoped BigOperators

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

theorem sum_crossoverSourcePositive_regular_quartic_le {k n : ℕ}
    (x : Fin n→X[k]) (E : Finset (Fin n)) {ε : ℝ} (_hε : 0≤ε)
    (hGood : ∀ i ∉ E, ∀ p, |ginibreHermitianTangentComponent (x i) p|≤ε) :
    (∑ i ∈ Eᶜ, (ginibreFrameCoordinateSize (x i))^4) ≤
      (Fintype.card K[k]:ℝ)*crossoverSourcePositiveDefectClippedQuartic ε
        (toLp 2 (crossoverPositiveDefectCoordinates E x)) := by
  let y (i : Fin n) (p : K[k]) := ginibreHermitianTangentComponent (x i) p
  let z := crossoverPositiveDefectCoordinates E x
  let d := (Fintype.card K[k]:ℝ)
  have hExact : crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 z)=
      ∑ i ∈ Eᶜ, ∑ p, (y i p)^4 := by
    unfold crossoverSourcePositiveDefectClippedQuartic
    change (∑ p : Fin n × K[k], min ((z p)^4) (ε^2*(z p)^2)) = _
    rw [Fintype.sum_prod_type]
    have hPoint (i : Fin n) : (∑ p : K[k], min ((z (i,p))^4) (ε^2*(z (i,p))^2))=
        if i ∉ E then ∑ p, (y i p)^4 else 0 := by
      by_cases hi : i ∈ E
      · simp [z,crossoverPositiveDefectCoordinates,hi]
      · simp only [hi,not_false_eq_true,ite_true,z,crossoverPositiveDefectCoordinates,ite_false]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hSq := pow_le_pow_left₀ (abs_nonneg _) (hGood i hi p) 2
        rw [sq_abs] at hSq
        apply min_eq_left
        rw [show (ginibreHermitianTangentComponent (x i) p)^4=(ginibreHermitianTangentComponent (x i) p)^2*
          (ginibreHermitianTangentComponent (x i) p)^2 by ring]
        exact mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
    simp_rw [hPoint]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hExact,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show (4:ℕ)=2*2 by decide,pow_mul,ginibreFrameCoordinateSize_sq,ginibreHermitianFrobeniusSq_eq_component]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset K[k]) (fun p ↦ (y i p)^2) (fun _ ↦ (1:ℝ))
  simpa only [y,mul_one,one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← pow_mul,mul_comm] using h

theorem sum_crossoverSourcePositive_cut_quartic_charge_le {k n : ℕ}
    (x : Fin n→X[k]) (D E : Finset (Fin n)) (hSub : D⊆E) {A γ : ℝ} (_hA : 0≤A) (hγ : 0≤γ)
    (hRegular : ∀ i ∉ D, A*(ginibreFrameCoordinateSize (x i))^4≤γ*crossoverPositiveDefectSiteCost (x i)) :
    A*(∑ i ∈ Dᶜ, (ginibreFrameCoordinateSize (x i))^4) ≤
      A*(∑ i ∈ Eᶜ, (ginibreFrameCoordinateSize (x i))^4)+γ*(∑ i ∈ E,crossoverPositiveDefectSiteCost (x i)) := by
  let f (i : Fin n) := A*(ginibreFrameCoordinateSize (x i))^4
  let g (i : Fin n) := γ*crossoverPositiveDefectSiteCost (x i)
  have hG (i : Fin n) : 0≤g i := mul_nonneg hγ (crossoverPositiveDefectSiteCost_nonneg _)
  have h (i : Fin n) : (if i∈Dᶜ then f i else 0)≤(if i∈Eᶜ then f i else 0)+(if i∈E then g i else 0) := by
    by_cases hi : i∈E
    · have hi' : i∉Eᶜ := by simpa only [Finset.mem_compl,not_not] using hi
      rw [ite_eq_right hi',ite_eq_left hi,zero_add]
      split_ifs with h
      · exact hRegular i (Finset.mem_compl.mp h)
      · exact hG i
    · have hD : i∉D := fun h ↦ hi (hSub h)
      rw [ite_eq_left (Finset.mem_compl.mpr hD),ite_eq_left (Finset.mem_compl.mpr hi),ite_eq_right hi,add_zero]
  have hS := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ ↦ h i)
  rw [Finset.sum_add_distrib] at hS
  simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,f,g,← Finset.mul_sum] at hS
  exact hS

end NHBandPoisson
