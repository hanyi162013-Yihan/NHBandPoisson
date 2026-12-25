module

public import NHBandPoisson.CrossoverCenterScalarPositiveSecondTrace
public import NHBandPoisson.CrossoverCenterPositiveStencilLimit
public import NHBandPoisson.CrossoverEdgeFrobeniusContraction

/-! The positive scalar center trace-log combines its local second
trace and its quadratic inverse contractions into one cyclic lag sum. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Fin.IntCast Fin.NatCast

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Entry" => ℤ × ℤ × ℚ

def crossoverCenterPositiveLocalLag {G : Type*} [Zero G] [One G] [DecidableEq G]
    (g₀ g₁ g₂ : ℂ) (h : G) : ℂ :=
  (if h=0 then (2/81)*g₀+(1/648)*(g₁+g₂) else 0)+
  (if h=1 then -(5/81)*g₀-(2/81)*(g₁+g₂) else 0)

def crossoverCenterPositiveWeightedStencil (f : Entry→Entry→ℂ) : ℂ :=
  (crossoverScalarPositiveEdgeLinearEntries.map fun u ↦ (crossoverScalarPositiveEdgeLinearEntries.map fun v ↦ ((u.2.2:ℂ)/9*((v.2.2:ℂ)/9))*f u v).sum).sum

def crossoverCenterPositiveTraceLogLag (h : J) : ℂ :=
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  crossoverCenterPositiveLocalLag (G⁻¹ (.inr 0) (.inr 0)) (G⁻¹ (.inr 1) (.inr 0))
    (G⁻¹ (.inr (-1)) (.inr 0)) h-
  crossoverCenterPositiveWeightedStencil (fun u v ↦ crossoverCenterScalarPositiveStencilLag u v h)/2

def crossoverCenterPositiveInfiniteTraceLogLag (h : ℤ) : ℂ :=
  let G := crossoverRankOneInfiniteFlatAugmentedInverse 0 false false
  crossoverCenterPositiveLocalLag (G 0) (G 1) (G (-1)) h-
  crossoverCenterPositiveWeightedStencil (fun u v ↦ crossoverCenterScalarPositiveStencilInfiniteLag u v h)/2

private theorem list_sum_map_sum_comm {α β : Type*} (t : List α) (s : Finset β) (f : α→β→ℂ) :
    (t.map fun a ↦ ∑ b ∈ s, f a b).sum=∑ b ∈ s, (t.map fun a ↦ f a b).sum := by
  induction t with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem list_sum_map_mul (t : List Entry) (a : ℂ) (f : Entry→ℂ) :
    (t.map fun u ↦ f u*a).sum=(t.map f).sum*a := by
  induction t with
  | nil => simp
  | cons u t ih => simp only [List.map_cons,List.sum_cons,add_mul,ih]

set_option maxHeartbeats 11000000 in
theorem crossoverEdgeTraceLogCoefficient_center_positive_scalar_eq_lag (b : J→ℝ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    crossoverEdgeTraceLogCoefficient G (crossoverCenterScalarPositiveLinear b) (crossoverCenterScalarPositiveSecond b) =
      ∑ h : J, crossoverCenterPositiveTraceLogLag h*∑ i : J, (b i:ℂ)*(b (i+h):ℂ) := by
  intro G
  let P (h : J) := ∑ i : J, (b i:ℂ)*(b (i+h):ℂ)
  let f (u v : Entry) (h : J) := crossoverCenterScalarPositiveStencilLag u v h
  have hTrace2 := trace_ginibreCenterInverse_mul_scalarPositiveSecond b
  change (G⁻¹*crossoverCenterScalarPositiveSecond b).trace = _ at hTrace2
  have hP₀ : P 0 = ((∑ i : J, (b i)^2:ℝ):ℂ) := by
    simp [P,pow_two,Complex.ofReal_sum,Complex.ofReal_mul]
  have hP₁ : P 1 = ((∑ i : J, b i*b (finRotate (l+1) i):ℝ):ℂ) := by
    simp only [P,Complex.ofReal_sum,Complex.ofReal_mul,finRotate_apply]
  have hLocal : (G⁻¹*crossoverCenterScalarPositiveSecond b).trace =
      ∑ h : J, crossoverCenterPositiveLocalLag (G⁻¹ (.inr 0) (.inr 0)) (G⁻¹ (.inr 1) (.inr 0))
        (G⁻¹ (.inr (-1)) (.inr 0)) h*P h := by
    rw [hTrace2]
    simp only [crossoverCenterPositiveLocalLag,add_mul,ite_mul,Finset.sum_add_distrib,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,hP₀,hP₁]
    push_cast
    ring
  have hSq : ((G⁻¹*crossoverCenterScalarPositiveLinear b)^2).trace =
      ∑ h : J, crossoverCenterPositiveWeightedStencil (fun u v ↦ f u v h)*P h := by
    rw [trace_sq_ginibreCenterInverse_mul_scalarPositiveLinear]
    change (crossoverScalarPositiveEdgeLinearEntries.map (fun u ↦ (crossoverScalarPositiveEdgeLinearEntries.map (fun v ↦ ((u.2.2:ℂ)/9*((v.2.2:ℂ)/9))*
      ∑ h : J, f u v h*P h)).sum)).sum = _
    simp only [Finset.mul_sum, list_sum_map_sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    unfold crossoverCenterPositiveWeightedStencil
    simp only [← mul_assoc,list_sum_map_mul]
  rw [crossoverEdgeTraceLogCoefficient,hLocal,hSq]
  change _ = ∑ h : J, crossoverCenterPositiveTraceLogLag h*P h
  simp only [crossoverCenterPositiveTraceLogLag,sub_mul,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  ring

end NHBandPoisson
