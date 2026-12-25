module

public import NHBandPoisson.CrossoverRankOneConjugateCoefficients
public import NHBandPoisson.CrossoverRankOneQuadraticFixedWindingLimit

/-! Negating the angular increments conjugates the quadratic
determinant trace at the same spectral parameter. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "M" => Matrix S S ℂ

def crossoverRankOneSiteEdgePhase (l : ℕ) (u : ℂˣ) :
    Matrix (Fin (l+1) ⊕ Fin (l+1)) (Fin (l+1) ⊕ Fin (l+1)) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ ↦ (u:ℂ)) (fun _ ↦ 1))

def crossoverRankOneSiteEdgeConjugation (u : ℂˣ) (G : M) : M :=
  crossoverRankOneSiteEdgePhase l u*G.map conj*crossoverRankOneSiteEdgePhase l u⁻¹

private theorem crossoverRankOneSiteEdgePhase_mul_inv (u : ℂˣ) :
    crossoverRankOneSiteEdgePhase l u*crossoverRankOneSiteEdgePhase l u⁻¹=(1:M) := by
  unfold crossoverRankOneSiteEdgePhase
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  cases i <;> simp

theorem crossoverRankOneSiteEdgeConjugation_mul (u : ℂˣ) (A B : M) :
    crossoverRankOneSiteEdgeConjugation u (A*B)=
      crossoverRankOneSiteEdgeConjugation u A*crossoverRankOneSiteEdgeConjugation u B := by
  unfold crossoverRankOneSiteEdgeConjugation
  rw [Matrix.map_mul]
  let T := crossoverRankOneSiteEdgePhase l u
  let U := crossoverRankOneSiteEdgePhase l u⁻¹
  have hU : U*T=1 := by
    simpa only [U,T,inv_inv] using crossoverRankOneSiteEdgePhase_mul_inv (l:=l) u⁻¹
  change T*(A.map conj*B.map conj)*U=(T*A.map conj*U)*(T*B.map conj*U)
  calc
    _ = T*(A.map conj*1*B.map conj)*U := by rw [Matrix.mul_one]
    _ = _ := by rw [← hU]; noncomm_ring

theorem crossoverRankOneSiteEdgeConjugation_one (u : ℂˣ) :
    crossoverRankOneSiteEdgeConjugation u (1:M)=1 := by
  unfold crossoverRankOneSiteEdgeConjugation
  rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one,crossoverRankOneSiteEdgePhase_mul_inv]

theorem trace_crossoverRankOneSiteEdgeConjugation (u : ℂˣ) (A : M) :
    (crossoverRankOneSiteEdgeConjugation u A).trace=conj A.trace := by
  unfold crossoverRankOneSiteEdgeConjugation
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
  have hU : crossoverRankOneSiteEdgePhase l u⁻¹*crossoverRankOneSiteEdgePhase l u=(1:M) := by
    simpa only [inv_inv] using crossoverRankOneSiteEdgePhase_mul_inv (l:=l) u⁻¹
  rw [hU,Matrix.one_mul]
  exact (AddMonoidHom.map_trace (starRingEnd ℂ) A).symm

set_option maxHeartbeats 2000000 in
theorem crossoverRankOneRegularCoefficientMatrix_conjugation (u : ℂˣ) (f : J → Fin 9 → ℂ) :
    crossoverRankOneRegularCoefficientMatrix l (fun i ↦ crossoverRankOneCoefficientConjugation (u:ℂ) (f i)) =
      crossoverRankOneSiteEdgeConjugation u (crossoverRankOneRegularCoefficientMatrix l f) := by
  have h (i j : J) (s t : Bool) :
      crossoverRankOneRegularCoefficientMatrix l (fun i ↦ crossoverRankOneCoefficientConjugation (u:ℂ) (f i))
          (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j) =
        crossoverRankOneSiteEdgeConjugation u (crossoverRankOneRegularCoefficientMatrix l f)
          (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j) := by
    rw [crossoverRankOneRegularCoefficientMatrix_apply]
    unfold crossoverRankOneSiteEdgeConjugation crossoverRankOneSiteEdgePhase
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.map_apply,crossoverRankOneRegularCoefficientMatrix_apply,
      map_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let d := crossoverRankOneRegularTermTemplate l c
    let d₀ := crossoverRankOneRegularTermTemplate 0 c
    have hMeta := crossoverRankOneRegularTermTemplate_labels l c
    have hx (b : Bool) (i : J) (r : ℂ) :
        (Sum.elim (fun _ ↦ r) (fun _ ↦ (1:ℂ))) (ginibreSiteEdgeLabel b i)=if b then r else 1 := by
      cases b <;> rfl
    simp only [hx]
    change (if s=d.rowSite ∧ t=d.colSite ∧ j=i+d.offset then
        crossoverRankOneCoefficientConjugation (u:ℂ) (f i) c else 0) =
      (if s then (u:ℂ) else 1)*conj (if s=d.rowSite ∧ t=d.colSite ∧ j=i+d.offset then f i c else 0)*
        (if t then (↑(u⁻¹):ℂ) else (1:ℂ))
    by_cases hc : s=d.rowSite ∧ t=d.colSite ∧ j=i+d.offset
    · have hs : s=d₀.rowSite := hc.1.trans hMeta.1
      have ht : t=d₀.colSite := hc.2.1.trans hMeta.2.1
      simp only [hc,crossoverRankOneCoefficientConjugation_apply]
      change ((if d₀.rowSite then (u:ℂ) else 1)*(if d₀.colSite then (u:ℂ) else 1)⁻¹)*conj (f i c)=_
      rw [← hs,← ht]
      cases s <;> cases t <;>
        simp [Units.val_inv_eq_inv_val,← hc.1,← hc.2.1] <;>
        first | rw [mul_right_comm, mul_inv_cancel₀ (Units.ne_zero u), one_mul] | ring
    · simp only [hc,ite_false,map_zero,mul_zero,zero_mul]
  ext (i|i) (j|j)
  · exact h i j true true
  · exact h i j true false
  · exact h i j false true
  · exact h i j false false

private theorem exists_crossoverRankOneConjugationPhase (a : ℂ) :
    ∃ u : ℂˣ, ‖(u:ℂ)‖=1 ∧ (u:ℂ)*conj a=a := by
  by_cases ha : a=0
  · subst a
    exact ⟨1,by simp,by simp⟩
  have hA : conj a≠0 := (map_ne_zero (starRingEnd ℂ)).mpr ha
  let u := Units.mk0 (a/conj a) (div_ne_zero ha hA)
  refine ⟨u,?_,?_⟩
  · change ‖a/conj a‖=1
    rw [norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr ha)]
  · change (a/conj a)*conj a=a
    exact div_mul_cancel₀ a hA

set_option maxHeartbeats 1700000 in
theorem crossoverRankOneRegularQuadraticTrace_angle_neg (hl : 3≤l+1) (a : ℂ)
    (ha : ‖a‖≤1) (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (b y : J → ℝ) :
    crossoverRankOneRegularQuadraticTrace a b (-y)=conj (crossoverRankOneRegularQuadraticTrace a b y) := by
  obtain ⟨u,hu,huA⟩ := exists_crossoverRankOneConjugationPhase a
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let B := crossoverRankOneRegularLinearMatrix a b y
  let Q := crossoverRankOneRegularQuadraticMatrix a b y
  let Φ := crossoverRankOneSiteEdgeConjugation (l:=l) u
  have hlc (v : Fin 5 → ℝ) := crossoverRankOneRegularLinearCoefficients_phaseReflection u hu a v
  have hqc (v : Fin 5 → ℝ) := crossoverRankOneRegularQuadraticCoefficients_phaseReflection u hu a v
  simp only [huA] at hlc hqc
  have hB : crossoverRankOneRegularLinearMatrix a b (-y)=Φ B := by
    unfold B Φ crossoverRankOneRegularLinearMatrix
    simp only [crossoverRankOneLocalIncrement_angle_neg,hlc,crossoverRankOneRegularCoefficientMatrix_conjugation]
  have hQ : crossoverRankOneRegularQuadraticMatrix a b (-y)=Φ Q := by
    unfold Q Φ crossoverRankOneRegularQuadraticMatrix
    simp only [crossoverRankOneLocalIncrement_angle_neg,hqc,crossoverRankOneRegularCoefficientMatrix_conjugation]
  have hFix : Φ G=G := by
    have hf := congrFun (crossoverRankOneRegularCoefficients_phaseReflection u hu) (a,0)
    simp only [Function.comp_apply,crossoverRankOneLocalPhaseReflection_apply,map_zero,huA] at hf
    unfold G Φ
    rw [← crossoverRankOneRegularCoefficients_zero_eq_flat hl a ha,
      ← crossoverRankOneRegularCoefficientMatrix_conjugation,← hf]
  have hInv : Φ G⁻¹=G⁻¹ := by
    have h := congrArg Φ (Matrix.mul_nonsing_inv G hG)
    change crossoverRankOneSiteEdgeConjugation u (G*G⁻¹)=crossoverRankOneSiteEdgeConjugation u (1:M) at h
    rw [crossoverRankOneSiteEdgeConjugation_mul,crossoverRankOneSiteEdgeConjugation_one] at h
    change Φ G*Φ G⁻¹=1 at h
    rw [hFix] at h
    exact (Matrix.inv_eq_right_inv h).symm
  have hMul (T : M) : Φ (G⁻¹*T)=G⁻¹*Φ T := by
    change crossoverRankOneSiteEdgeConjugation u (G⁻¹*T)=G⁻¹*Φ T
    rw [crossoverRankOneSiteEdgeConjugation_mul]
    exact congrArg (·*Φ T) hInv
  unfold crossoverRankOneRegularQuadraticTrace
  dsimp only
  rw [hB,hQ]
  change (G⁻¹*Φ Q).trace-((G⁻¹*Φ B)*(G⁻¹*Φ B)).trace/2=
    conj ((G⁻¹*Q).trace-((G⁻¹*B)*(G⁻¹*B)).trace/2)
  rw [← hMul Q,← hMul B]
  simp only [Φ,← crossoverRankOneSiteEdgeConjugation_mul,trace_crossoverRankOneSiteEdgeConjugation,
    map_sub,map_div₀,map_ofNat]

end NHBandPoisson
