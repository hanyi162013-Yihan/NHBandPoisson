module

public import NHBandPoisson.CrossoverRankOneQuadraticTraceMonomials
public import NHBandPoisson.CrossoverWeightedPairLagLimit

/-! Evaluation of the actual rank-one quadratic trace on the two
Gaussian reference fields. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Fin.IntCast Fin.NatCast Fin.CommRing ProbabilityTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOneReferenceIncrement {n : ℕ} (w : ℕ → ℝ) (W : ℝ) (s : Bool)
    (x : (Fin n → ℝ)×(Fin n → ℝ)) (i : Fin n) : ℝ :=
  crossoverFilteredInnovation (finRotate n).symm (Finset.range n) w
    (if s then x.1 else x.2) i / Real.sqrt W

theorem crossoverRankOneIncrementProductSum_reference_eq (w : ℕ → ℝ) {W : ℝ} (hW : 0≤W)
    (x : (J → ℝ)×(J → ℝ)) (d : J) (r s : Fin 5) :
    crossoverRankOneIncrementProductSum (crossoverRankOneReferenceIncrement w W true x)
      (crossoverRankOneReferenceIncrement w W false x) d r s =
      crossoverScalarPairLagAverage w W (d+Int.cast (crossoverRankOneIncrementOffset s-
        crossoverRankOneIncrementOffset r)) (crossoverRankOneIncrementField r)
        (crossoverRankOneIncrementField s) x := by
  rw [crossoverRankOneIncrementProductSum_eq_shift]
  have h (t : Bool) : crossoverRankOneIncrementSelect (crossoverRankOneReferenceIncrement w W true x)
      (crossoverRankOneReferenceIncrement w W false x) t=crossoverRankOneReferenceIncrement w W t x := by
    cases t <;> rfl
  simp only [h,crossoverRankOneReferenceIncrement,crossoverScalarPairLagAverage,div_mul_div_comm,
    ← pow_two,Real.sq_sqrt hW,Finset.sum_div]

def crossoverRankOneRegularQuadraticTrace (a : ℂ) (b y : J → ℝ) : ℂ :=
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let B := crossoverRankOneRegularLinearMatrix a b y
  let Q := crossoverRankOneRegularQuadraticMatrix a b y
  (G⁻¹*Q).trace-((G⁻¹*B)*(G⁻¹*B)).trace/2

def crossoverRankOneRegularSingleTraceWeight (n : ℕ) (a : ℂ) (c : Fin 9) (r : Fin 2 → Fin 5)
    (j : Fin (n+1)) : ℂ :=
  if j=0 then crossoverRankOneRegularSingleTraceCoefficient n a c*
    crossoverRankOneLocalQuadraticMonomial a r c else 0

def crossoverRankOneRegularDoubleTraceWeight (n : ℕ) (a : ℂ) (c d : Fin 9) (r s : Fin 5)
    (j : Fin (n+1)) : ℂ :=
  crossoverRankOneRegularTraceLagCoefficient n a c d j*
    crossoverRankOneLocalLinearMonomial a r c*crossoverRankOneLocalLinearMonomial a s d

theorem crossoverRankOneRegularQuadraticTrace_reference_eq (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (w : ℕ → ℝ) {W : ℝ} (hW : 0≤W) (x : (J → ℝ)×(J → ℝ)) :
    let b := crossoverRankOneReferenceIncrement w W true x
    let y := crossoverRankOneReferenceIncrement w W false x
    crossoverRankOneRegularQuadraticTrace a b y =
      (∑ c : Fin 9, ∑ r : Fin 2 → Fin 5,
        crossoverWeightedPairLagSum w W (crossoverRankOneRegularSingleTraceWeight l a c r)
          (crossoverRankOneIncrementOffset (r 1)-crossoverRankOneIncrementOffset (r 0))
          (crossoverRankOneIncrementField (r 0)) (crossoverRankOneIncrementField (r 1)) x)-
      (∑ c : Fin 9, ∑ d : Fin 9, ∑ r : Fin 5, ∑ s : Fin 5,
        crossoverWeightedPairLagSum w W (crossoverRankOneRegularDoubleTraceWeight l a c d r s)
          (crossoverRankOneIncrementOffset s-crossoverRankOneIncrementOffset r)
          (crossoverRankOneIncrementField r) (crossoverRankOneIncrementField s) x)/2 := by
  intro b y
  dsimp only [crossoverRankOneRegularQuadraticTrace]
  rw [trace_crossoverRankOneRegularQuadraticMatrix_eq_monomials a hG,
    trace_crossoverRankOneRegularLinearMatrix_square_eq_monomials a hG]
  simp only [b,y,crossoverRankOneIncrementProductSum_reference_eq w hW]
  congr 1
  · apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    unfold crossoverWeightedPairLagSum crossoverRankOneRegularSingleTraceWeight
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,zero_add,← mul_assoc]
  · congr 1
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    simp only [crossoverWeightedPairLagSum,crossoverRankOneRegularDoubleTraceWeight,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

def crossoverRankOneInfiniteSingleTraceCoefficient (a : ℂ) (c : Fin 9) : ℂ :=
  let u := crossoverRankOneRegularTermTemplate 0 c
  crossoverRankOneInfiniteFlatAugmentedInverse a u.colSite u.rowSite (crossoverRankOneRegularIntegerOffset c)

theorem tendsto_crossoverRankOneRegularSingleTraceCoefficient {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (c : Fin 9) :
    Tendsto (fun n ↦ crossoverRankOneRegularSingleTraceCoefficient (l n) (a n) c) atTop
      (𝓝 (crossoverRankOneInfiniteSingleTraceCoefficient a₀ c)) := by
  let u := crossoverRankOneRegularTermTemplate 0 c
  have h := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag hδ hδ₁ a a₀ ha hA hBulk l hl
    (fun _ ↦ 0) u.colSite u.rowSite (crossoverRankOneRegularIntegerOffset c)
  refine h.congr fun n ↦ ?_
  have h₁ := crossoverRankOneRegularTermTemplate_labels (l n) c
  dsimp only at h₁
  simp only [crossoverRankOneRegularSingleTraceCoefficient,h₁.1,h₁.2.1,h₁.2.2,u,zero_add]

end NHBandPoisson
