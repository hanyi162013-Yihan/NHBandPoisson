module

public import NHBandPoisson.CrossoverBulkPositiveTraceReadout
public import NHBandPoisson.CrossoverBulkPositiveCouplingCoordinateEnergy
public import NHBandPoisson.CrossoverBulkBilinearLagStability

/-! The extensive positive trace changes by at most a product of
the squared-energy norms of the fields and their difference. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "D" => (Fin 3→X)
local notation "M" => Matrix F F ℂ

def crossoverBulkPositiveQuadraticTraceBilin (c : Fin 9) : D→ₗ[ℝ] D→ₗ[ℝ] ℂ :=
  (crossoverBulkPhysicalPositiveQuadraticStencil c).compr₂ₛₗ (Matrix.traceLinearMap F ℝ ℂ)

def crossoverBulkPositivePairTraceBilin (c d : Fin 9) : D→ₗ[ℝ] D→ₗ[ℝ] ℂ :=
  ((LinearMap.mul ℝ M).compl₁₂ (crossoverBulkPhysicalPositiveLinearStencil c)
    (crossoverBulkPhysicalPositiveLinearStencil d)).compr₂ₛₗ (Matrix.traceLinearMap F ℝ ℂ)

private theorem norm_crossoverBulkPositiveTraceWeight_le (a : ℂ) (ha : ‖a‖≤1) (c : Fin 9) :
    ‖crossoverBulkPositiveTraceWeight a c‖≤1 := by
  have hq : ‖a‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg a) ha 2
  have hRight : ‖crossoverBulkFlatRightScalar a c‖≤1 := by
    fin_cases c <;> try simp [crossoverBulkFlatRightScalar]
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hq)]
    linarith only [sq_nonneg ‖a‖]
  have hScalar : ‖crossoverBulkTermScalar a c‖≤1 := by
    fin_cases c <;> simp [crossoverBulkTermScalar,ha]
  rw [crossoverBulkPositiveTraceWeight,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hRight).trans hScalar

set_option maxHeartbeats 7900000 in
theorem exists_norm_sub_crossoverBulkPhysicalPositiveTrace_le {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (l : ℕ),3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 → ∀ x y : J[l]→X,
      ‖crossoverBulkPhysicalPositiveTrace a x-crossoverBulkPhysicalPositiveTrace a y‖≤
        C*(Real.sqrt (∑ i,‖x i-y i‖^2)*(Real.sqrt (∑ i,‖x i‖^2)+Real.sqrt (∑ i,‖y i‖^2))) := by
  obtain ⟨S,u,hS,hu,hu₁,hInv⟩ := exists_crossoverRankOneFlatInverse_entry_geometric hδ
  obtain ⟨B,r,hB,hr,hr₁,hLag⟩ := exists_crossoverRankOneRegularTraceLagCoefficient_geometric hδ
  choose U hU HB using fun c : Fin 9 ↦ exists_bound_crossoverBilinear_eval
    (crossoverBulkPositiveQuadraticTraceBilin (k:=k) c)
  choose V hV HC using fun c d : Fin 9 ↦ exists_bound_crossoverBilinear_eval
    (crossoverBulkPositivePairTraceBilin (k:=k) c d)
  let D₀ := B*(2*(1-r)⁻¹)
  have hD₀ : 0≤D₀ := by unfold D₀; positivity
  let C := 3*(k+1:ℝ)*(S*(∑ c,U c)+D₀*(∑ c,∑ d,V c d)/2)
  have hCU : 0≤∑ c,U c := Finset.sum_nonneg fun c _ ↦ hU c
  have hCV : 0≤∑ c,∑ d,V c d := Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun d _ ↦ hV c d
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro l hl a ha x y
  let E (x : J[l]→X) := Real.sqrt (∑ i,‖x i‖^2)
  let z : J[l]→X := fun i ↦ x i-y i
  let e := E z*(E x+E y)
  have he : 0≤e := by unfold e E; positivity
  let X₁ := crossoverBulkPositiveNeighborField x
  let X₂ := crossoverBulkPositiveNeighborField y
  have hDiff : (fun i ↦ X₁ i-X₂ i)=crossoverBulkPositiveNeighborField z := rfl
  have hN (u : J[l]→X) : Real.sqrt (∑ i,‖crossoverBulkPositiveNeighborField u i‖^2)≤
      Real.sqrt 3*E u := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
    exact Real.sqrt_le_sqrt (sum_sq_norm_crossoverBulkPositiveNeighborField_le u)
  have hLocal (Q : D→ₗ[ℝ] D→ₗ[ℝ] ℂ) {M₀ : ℝ} (hM₀ : 0≤M₀)
      (hQ : ∀ u v,‖Q u v‖≤M₀*(‖u‖*‖v‖)) (j : J[l]) :
      ‖(∑ i,Q (X₁ i) (X₁ (i+j)))-(∑ i,Q (X₂ i) (X₂ (i+j)))‖≤3*M₀*e := by
    refine (norm_sub_sum_bilinear_cyclicLag_le Q hM₀ hQ X₁ X₂ X₁ X₂ j).trans ?_
    simp_rw [show ∀ i, X₁ i-X₂ i=crossoverBulkPositiveNeighborField z i from congrFun hDiff]
    have h₁ := mul_le_mul (hN z) (hN x) (Real.sqrt_nonneg _) (by unfold E; positivity)
    have h₂ := mul_le_mul (hN y) (hN z) (Real.sqrt_nonneg _) (by unfold E; positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hM₀).trans_eq ?_
    have hSqrt : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
    rw [show M₀*(Real.sqrt 3*E z*(Real.sqrt 3*E x)+Real.sqrt 3*E y*(Real.sqrt 3*E z))=
      (Real.sqrt 3)^2*M₀*e by unfold e; ring,hSqrt]
  have hWeight (c : Fin 9) : ‖crossoverBulkPositiveTraceWeight a c‖≤1 :=
    norm_crossoverBulkPositiveTraceWeight_le a
      ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [ha,hδ])) c
  have hQ (c : Fin 9) :
      ‖crossoverBulkPositiveTraceSingleReadout a x c-crossoverBulkPositiveTraceSingleReadout a y c‖≤
        (k+1:ℝ)*(3*U c*e) := by
    unfold crossoverBulkPositiveTraceSingleReadout
    rw [← mul_sub,norm_mul,norm_mul,← Nat.cast_one,← Nat.cast_add,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    refine mul_le_mul (mul_le_of_le_one_right (by positivity) (hWeight c)) ?_
      (norm_nonneg _) (by positivity)
    simpa only [add_zero,crossoverBulkPositiveQuadraticTraceBilin,LinearMap.compr₂ₛₗ_apply,
      Matrix.traceLinearMap_apply,X₁,X₂] using hLocal (crossoverBulkPositiveQuadraticTraceBilin c) (hU c) (HB c) 0
  have hP (c d : Fin 9) (j : J[l]) :
      ‖crossoverBulkPositiveTracePairReadout a x c d j-crossoverBulkPositiveTracePairReadout a y c d j‖≤
        (k+1:ℝ)*(3*V c d*e) := by
    unfold crossoverBulkPositiveTracePairReadout
    rw [← mul_sub,norm_mul,norm_mul,norm_mul,← Nat.cast_one,← Nat.cast_add,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    refine mul_le_mul ((mul_le_of_le_one_right (by positivity) (hWeight d)).trans
      (mul_le_of_le_one_right (by positivity) (hWeight c))) ?_ (norm_nonneg _) (by positivity)
    exact hLocal (crossoverBulkPositivePairTraceBilin c d) (hV c d) (HC c d) j
  let S₁ := crossoverRankOneRegularSingleTraceCoefficient l a
  let T₁ := crossoverRankOneRegularTraceLagCoefficient l a
  have hS₁ (c : Fin 9) : ‖S₁ c‖≤S := by
    have h := hInv l hl a ha (crossoverRankOneRegularTermTemplate l c).colSite
      (crossoverRankOneRegularTermTemplate l c).rowSite (crossoverRankOneRegularTermTemplate l c).offset 0
    exact h.trans (mul_le_of_le_one_right hS.le (pow_le_one₀ hu.le hu₁.le))
  have hT₁ (c d : Fin 9) : (∑ j,‖T₁ c d j‖)≤D₀ := by
    calc
      _ ≤ ∑ j : J[l],B*r^(cyclicBlockDistance j 0) := Finset.sum_le_sum fun j _ ↦ hLag l hl a ha c d j
      _ ≤ _ := by
        simp only [← Finset.mul_sum,cyclicBlockDistance_comm _ (0:J[l])]
        exact mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le (0:J[l]) hr.le hr₁) hB.le
  let A₁ := ∑ c,S₁ c*(crossoverBulkPositiveTraceSingleReadout a x c-crossoverBulkPositiveTraceSingleReadout a y c)
  let A₂ := ∑ c,∑ d,∑ j,T₁ c d j*(crossoverBulkPositiveTracePairReadout a x c d j-
    crossoverBulkPositiveTracePairReadout a y c d j)
  have hAlg : crossoverBulkPhysicalPositiveTrace a x-crossoverBulkPhysicalPositiveTrace a y=A₁-A₂/2 := by
    simp only [crossoverBulkPhysicalPositiveTrace_eq_traceLag a
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1,A₁,A₂,S₁,T₁,mul_sub,
      Finset.sum_sub_distrib,sub_div]
    ring
  have hA₁ : ‖A₁‖≤S*((k+1:ℝ)*(3*(∑ c,U c)*e)) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ ∑ c,S*((k+1:ℝ)*(3*U c*e)) := Finset.sum_le_sum fun c _ ↦
        mul_le_mul (hS₁ c) (hQ c) (norm_nonneg _) hS.le
      _ = _ := by simp only [Finset.mul_sum,Finset.sum_mul]
  have hA₂ : ‖A₂‖≤D₀*((k+1:ℝ)*(3*(∑ c,∑ d,V c d)*e)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ c,∑ d,∑ j,‖T₁ c d j‖*((k+1:ℝ)*(3*V c d*e)) := by
        exact Finset.sum_le_sum fun c _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun d _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hP c d j) (norm_nonneg _)))
      _ ≤ ∑ c,∑ d,D₀*((k+1:ℝ)*(3*V c d*e)) := by
        simp only [← Finset.sum_mul]
        exact Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦
          mul_le_mul_of_nonneg_right (hT₁ c d)
            (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (hV c d)) he))
      _ = _ := by simp only [Finset.mul_sum,Finset.sum_mul]
  rw [hAlg]
  apply (norm_sub_le _ _).trans
  rw [norm_div,Complex.norm_ofNat]
  exact (add_le_add hA₁ (div_le_div_of_nonneg_right hA₂ (by norm_num))).trans_eq (by unfold C; ring)

end NHBandPoisson
