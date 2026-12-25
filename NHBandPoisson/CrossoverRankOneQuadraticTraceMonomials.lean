module

public import NHBandPoisson.CrossoverRankOneQuadraticMonomials
public import NHBandPoisson.CrossoverRankOneRegularLinearTrace
public import NHBandPoisson.CrossoverRankOneFlatInverseLimit

/-! Exact monomial form of the quadratic trace-log of the
rank-one regular chart, expressed in shifted increment products. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOneIncrementField (r : Fin 5) : Bool :=
  ![true,true,true,false,false] r

def crossoverRankOneIncrementOffset (r : Fin 5) : ℤ :=
  ![-1,0,1,-1,0] r

def crossoverRankOneIncrementSelect (b y : J → ℝ) (s : Bool) : J → ℝ :=
  if s then b else y

theorem crossoverRankOneLocalIncrement_apply_offset (b y : J → ℝ) (i : J) (r : Fin 5) :
    crossoverRankOneLocalIncrement b y i r =
      crossoverRankOneIncrementSelect b y (crossoverRankOneIncrementField r)
        (i+Int.cast (crossoverRankOneIncrementOffset r)) := by
  fin_cases r <;> simp [crossoverRankOneLocalIncrement,crossoverRankOneIncrementSelect,
    crossoverRankOneIncrementField,crossoverRankOneIncrementOffset,sub_eq_add_neg]

def crossoverRankOneIncrementProductSum (b y : J → ℝ) (d : J) (r s : Fin 5) : ℝ :=
  ∑ i, crossoverRankOneLocalIncrement b y i r*crossoverRankOneLocalIncrement b y (i+d) s

theorem crossoverRankOneIncrementProductSum_eq_shift (b y : J → ℝ) (d : J) (r s : Fin 5) :
    let f := crossoverRankOneIncrementSelect b y (crossoverRankOneIncrementField r)
    let g := crossoverRankOneIncrementSelect b y (crossoverRankOneIncrementField s)
    let t : J := Int.cast (crossoverRankOneIncrementOffset s-crossoverRankOneIncrementOffset r)
    crossoverRankOneIncrementProductSum b y d r s=∑ i, f i*g (i+(d+t)) := by
  intro f g t
  let p : J := Int.cast (crossoverRankOneIncrementOffset r)
  let q : J := Int.cast (crossoverRankOneIncrementOffset s)
  have h : t=q-p := Int.cast_sub _ _
  have hShift (i : J) : i+d+q=(i+p)+(d+t) := by rw [h]; abel
  change (∑ i, crossoverRankOneLocalIncrement b y i r*crossoverRankOneLocalIncrement b y (i+d) s)=_
  simp only [crossoverRankOneLocalIncrement_apply_offset]
  change (∑ i, f (i+p)*g (i+d+q))=_
  simp only [hShift]
  exact Equiv.sum_comp (Equiv.addRight p) (fun i ↦ f i*g (i+(d+t)))

def crossoverRankOneRegularSingleTraceCoefficient (n : ℕ) (a : ℂ) (c : Fin 9) : ℂ :=
  let G := ginibreFlatAugmentedSiteEdge (n+1) a
  let u := crossoverRankOneRegularTermTemplate n c
  G⁻¹ (ginibreSiteEdgeLabel u.colSite u.offset) (ginibreSiteEdgeLabel u.rowSite 0)

theorem trace_crossoverRankOneRegularQuadraticMatrix_eq_monomials
    (a : ℂ) (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (b y : J → ℝ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    (G⁻¹*crossoverRankOneRegularQuadraticMatrix a b y).trace =
      ∑ c, crossoverRankOneRegularSingleTraceCoefficient l a c*
        (∑ r : Fin 2 → Fin 5, crossoverRankOneLocalQuadraticMonomial a r c*
          (crossoverRankOneIncrementProductSum b y 0 (r 0) (r 1):ℂ)) := by
  intro G
  rw [crossoverRankOneRegularQuadraticMatrix,trace_mul_crossoverRankOneRegularCoefficientMatrix a hG]
  simp only [crossoverRankOneRegularSingleTraceCoefficient]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg
    (G⁻¹ (ginibreSiteEdgeLabel (crossoverRankOneRegularTermTemplate l c).colSite
        (crossoverRankOneRegularTermTemplate l c).offset)
      (ginibreSiteEdgeLabel (crossoverRankOneRegularTermTemplate l c).rowSite 0)*·) ?_
  simp_rw [crossoverRankOneRegularQuadraticCoefficients_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum]
  simp only [crossoverRankOneIncrementProductSum,add_zero,Complex.ofReal_sum]

theorem trace_crossoverRankOneRegularLinearMatrix_square_eq_monomials
    (a : ℂ) (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (b y : J → ℝ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let B := crossoverRankOneRegularLinearMatrix a b y
    ((G⁻¹*B)*(G⁻¹*B)).trace =
      ∑ c, ∑ d, ∑ j : J, crossoverRankOneRegularTraceLagCoefficient l a c d j*
        (∑ r : Fin 5, ∑ s : Fin 5, crossoverRankOneLocalLinearMonomial a r c*
          crossoverRankOneLocalLinearMonomial a s d*(crossoverRankOneIncrementProductSum b y j r s:ℂ)) := by
  intro G B
  unfold B crossoverRankOneRegularLinearMatrix
  rw [trace_mul_crossoverRankOneRegularCoefficientMatrix_mul a hG]
  let v (i : J) := crossoverRankOneLocalIncrement b y i
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  apply congrArg (crossoverRankOneRegularTraceLagCoefficient l a c d j*·)
  simp_rw [crossoverRankOneRegularLinearCoefficients_eq_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [crossoverRankOneIncrementProductSum,v,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end NHBandPoisson
