module

public import NHBandPoisson.CrossoverRankOneRegularQuadraticDeterminant

/-! The quadratic trace of any two arrays of local coefficients is a
cyclic lag sum with explicit coefficients from the flat inverse. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "M" => Matrix S S ℂ

def crossoverRankOneRegularTraceLagCoefficient (n : ℕ) (a : ℂ) (c d : Fin 9) (j : Fin (n+1)) : ℂ :=
  let G := ginibreFlatAugmentedSiteEdge (n+1) a
  let u := crossoverRankOneRegularTermTemplate n c
  let v := crossoverRankOneRegularTermTemplate n d
  G⁻¹ (ginibreSiteEdgeLabel u.colSite u.offset) (ginibreSiteEdgeLabel v.rowSite j) *
    G⁻¹ (ginibreSiteEdgeLabel v.colSite (j+v.offset)) (ginibreSiteEdgeLabel u.rowSite 0)

private theorem trace_mul_single_mul_single (A : M) (r s u v : S) (c d : ℂ) :
    ((A*Matrix.single r s c)*(A*Matrix.single u v d)).trace =
      (A s u*A v r)*(c*d) := by
  rw [← Matrix.mul_assoc,Matrix.trace_mul_single,Matrix.mul_apply]
  have h (j : S) : (A*Matrix.single r s c) v j =
      if j=s then A v r*c else 0 := by
    split_ifs with hj
    · rw [hj,Matrix.mul_single_apply_same]
    · exact Matrix.mul_single_apply_of_ne c r s v j hj A
  simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (A v r*c*A s u)*d=_
  ring

set_option maxHeartbeats 850000 in
theorem trace_mul_crossoverRankOneRegularCoefficientMatrix_mul
    (a : ℂ) (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (f g : J → Fin 9 → ℂ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    ((G⁻¹*crossoverRankOneRegularCoefficientMatrix l f)*
      (G⁻¹*crossoverRankOneRegularCoefficientMatrix l g)).trace =
      ∑ c : Fin 9, ∑ d : Fin 9, ∑ j : J, crossoverRankOneRegularTraceLagCoefficient l a c d j*
        (∑ i : J, f i c*g (i+j) d) := by
  intro G
  let U (c : Fin 9) (i : J) (z : ℂ) : M :=
    let t := crossoverRankOneRegularTermTemplate l c
    Matrix.single (ginibreSiteEdgeLabel t.rowSite i) (ginibreSiteEdgeLabel t.colSite (i+t.offset)) z
  change ((G⁻¹*(∑ c : Fin 9, ∑ i : J, U c i (f i c)))*
    (G⁻¹*(∑ d : Fin 9, ∑ k : J, U d k (g k d)))).trace=_
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
  let T (c d : Fin 9) (i k : J) := ((G⁻¹*U c i (f i c))*(G⁻¹*U d k (g k d))).trace
  change (∑ d, ∑ k, ∑ c, ∑ i, T c d i k)=_
  have hOrder : (∑ d, ∑ k, ∑ c, ∑ i, T c d i k)=(∑ c, ∑ d, ∑ i, ∑ k, T c d i k) := by
    calc
      _ = ∑ d, ∑ c, ∑ k, ∑ i, T c d i k :=
        Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
  rw [hOrder]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hTerm (i j : J) :
      ((G⁻¹*U c i (f i c))*(G⁻¹*U d (i+j) (g (i+j) d))).trace =
        crossoverRankOneRegularTraceLagCoefficient l a c d j*(f i c*g (i+j) d) := by
    let u := crossoverRankOneRegularTermTemplate l c
    let v := crossoverRankOneRegularTermTemplate l d
    unfold U
    rw [trace_mul_single_mul_single]
    let e := Equiv.sumCongr (Equiv.addRight i) (Equiv.addRight i)
    have hInv := ginibreFlatAugmentedSiteEdge_inv_addRight a hG i
    have he (s : Bool) (p : J) : e (ginibreSiteEdgeLabel s p)=ginibreSiteEdgeLabel s (i+p) := by
      cases s <;> simp [e,ginibreSiteEdgeLabel,add_comm]
    have hFirst := congrArg (fun X : M ↦ X (ginibreSiteEdgeLabel u.colSite u.offset)
      (ginibreSiteEdgeLabel v.rowSite j)) hInv
    have hSecond := congrArg (fun X : M ↦ X (ginibreSiteEdgeLabel v.colSite (j+v.offset))
      (ginibreSiteEdgeLabel u.rowSite 0)) hInv
    change G⁻¹ (e (ginibreSiteEdgeLabel u.colSite u.offset)) (e (ginibreSiteEdgeLabel v.rowSite j)) =
      G⁻¹ (ginibreSiteEdgeLabel u.colSite u.offset) (ginibreSiteEdgeLabel v.rowSite j) at hFirst
    change G⁻¹ (e (ginibreSiteEdgeLabel v.colSite (j+v.offset))) (e (ginibreSiteEdgeLabel u.rowSite 0)) =
      G⁻¹ (ginibreSiteEdgeLabel v.colSite (j+v.offset)) (ginibreSiteEdgeLabel u.rowSite 0) at hSecond
    simp only [he,add_zero,← add_assoc] at hFirst hSecond
    change (G⁻¹ (ginibreSiteEdgeLabel u.colSite (i+u.offset)) (ginibreSiteEdgeLabel v.rowSite (i+j))*
      G⁻¹ (ginibreSiteEdgeLabel v.colSite (i+j+v.offset)) (ginibreSiteEdgeLabel u.rowSite i))*
      (f i c*g (i+j) d)=_
    rw [hFirst,hSecond]
    rfl
  have hShift (i : J) :
      (∑ k : J, ((G⁻¹*U c i (f i c))*(G⁻¹*U d k (g k d))).trace) =
        ∑ j : J, crossoverRankOneRegularTraceLagCoefficient l a c d j*(f i c*g (i+j) d) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    exact Finset.sum_congr rfl (fun j _ ↦ hTerm i j)
  unfold T
  simp_rw [hShift]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

end NHBandPoisson
