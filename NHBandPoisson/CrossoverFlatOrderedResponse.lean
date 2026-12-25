module

public import NHBandPoisson.CrossoverCausalLocalContraction
public import NHBandPoisson.CrossoverFlatSiteEdgeZeroMode
public import NHBandPoisson.CrossoverRankOneRegularTraceLagDecay

/-! The flat site-edge inverse acts on a slowly varying two-point
kernel by its exact zero mode up to a normalized Hilbert–Schmidt error.
Both orientations of the causal cut use the same estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ

def crossoverFlatResponse (a : ℂ) (s t : Bool) : M :=
  fun i j ↦ (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
    (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j)

def crossoverFlatResponseScalar (a : ℂ) (s t : Bool) : ℂ :=
  if s=t then (if s then ((1-‖a‖^2:ℝ):ℂ)⁻¹ else (3/2:ℂ)) else 0

private theorem crossover_geometric_row_tail_le (A : M) {K q : ℝ}
    (hK : 0≤K) (hq : 0≤q) (hq₁ : q<1)
    (hA : ∀ i j,‖A i j‖≤K*(q^2)^(cyclicBlockDistance i j))
    (i : J) (m : ℕ) :
    (∑ j with m<cyclicBlockDistance i j,‖A i j‖)≤(2*K*(1-q)⁻¹)*q^m := by
  let S := (Finset.univ : Finset J).filter (fun j ↦ m<cyclicBlockDistance i j)
  calc
    _ ≤ ∑ j∈S,(K*q^m)*q^(cyclicBlockDistance i j) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := le_of_lt (Finset.mem_filter.mp hj).2
      refine (hA i j).trans ?_
      rw [pow_two,mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq hq₁.le h) hK) (pow_nonneg hq _)
    _ ≤ (K*q^m)*(2*(1-q)⁻¹) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (pow_nonneg hq _))
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ ↦ pow_nonneg hq _)).trans (sum_pow_cyclicBlockDistance_le i hq hq₁)
    _ = _ := by ring

theorem exists_crossoverFlatResponse_orderedLocalContraction
    {δ : ℝ} (hδ : 0<δ) :
    ∃ K q : ℝ, 0<K ∧ 0<q ∧ q<1 ∧
      ∀ {l : ℕ}, 3≤l+1 → ∀ (a : ℂ), δ≤1-‖a‖^2 →
      ∀ (s t upper : Bool) (U : Matrix (Fin (l+1)) (Fin (l+1)) ℂ) (m : ℕ) {B ε : ℝ},
      0≤B → 0≤ε → (∀ i j, ‖U i j‖≤B) →
      (∀ i j k, openBlockDistance i k≤m → ‖U k j-U i j‖≤ε) →
      let V := crossoverOrderedMatrix upper U
      let R := crossoverFlatResponse (l:=l) a s t*V-crossoverFlatResponseScalar a s t • V
      ginibreComplexFrobeniusSq R/(l+1:ℝ)^2≤
        (K*ε+2*B*(K*q^m))^2+(2*B*K)^2*(2*(2*(m:ℝ)+1)/(l+1:ℝ)) := by
  obtain ⟨C,ρ,hC,hρ,hρ₁,H⟩ := exists_crossoverRankOneFlatInverse_entry_geometric hδ
  let q := Real.sqrt ρ
  have hq : 0<q := Real.sqrt_pos.mpr hρ
  have hq₂ : q^2=ρ := Real.sq_sqrt hρ.le
  have hq₁ : q<1 := (sq_lt_sq₀ hq.le zero_le_one).mp (by rw [hq₂,one_pow]; exact hρ₁)
  let K := 2*C*(1-q)⁻¹
  have hK : 0<K := by positivity [sub_pos.mpr hq₁]
  refine ⟨K,q,hK,hq,hq₁,?_⟩
  intro l hL a ha s t upper U m B ε hB hε hU hSlow V R
  let A := crossoverFlatResponse (l:=l) a s t
  have hA (i j : Fin (l+1)) : ‖A i j‖≤C*(q^2)^(cyclicBlockDistance i j) := by
    rw [hq₂]
    exact H l hL a ha s t i j
  have hRows (i : Fin (l+1)) : (∑ j,‖A i j‖)≤K := by
    calc
      _ ≤ ∑ j,C*q^(cyclicBlockDistance i j) := by
        refine Finset.sum_le_sum fun j _ ↦ (hA i j).trans ?_
        rw [pow_two,mul_pow,← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg hC.le (pow_nonneg hq.le _))
          (pow_le_one₀ hq.le hq₁.le)
      _ ≤ K := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le i hq.le hq₁)
          hC.le).trans_eq (by unfold K; ring)
  have hDiag (i : Fin (l+1)) : (∑ j,A i j)=crossoverFlatResponseScalar a s t :=
    ginibreFlatAugmentedSiteEdge_inverse_row_sum a hδ ha s t i
  have hRowEq : crossoverRowSumDiagonal A*V=crossoverFlatResponseScalar a s t • V := by
    ext i j
    simp only [crossoverRowSumDiagonal,Matrix.diagonal_mul,hDiag,Matrix.smul_apply,smul_eq_mul]
  have h := crossover_orderedLocalContraction_error_sq_le upper A U m hK.le
    (mul_nonneg hK.le (pow_nonneg hq.le _)) hB hε hRows
    (fun i ↦ crossover_geometric_row_tail_le A hC.le hq.le hq₁ hA i m) hU hSlow
  change (∑ i,∑ j,‖(A*V-crossoverRowSumDiagonal A*V) i j‖^2)/_≤_ at h
  rw [hRowEq,Finset.sum_comm] at h
  simpa only [ginibreComplexFrobeniusSq,Nat.cast_succ,A,R] using h

end NHBandPoisson
