module

public import NHBandPoisson.CrossoverCenterPositiveTraceLog
public import NHBandPoisson.CrossoverProbabilityMeanList

/-! The exact positive linear trace-square has its stationary limit
on the pinned scalar Gaussian reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology Fin.CommRing Fin.IntCast Fin.NatCast

namespace NHBandPoisson

local notation "Entry" => ℤ × ℤ × ℚ
local notation "S₀" => crossoverScalarPositiveEdgeLinearEntries

private theorem mem_positiveStencil_bounds (u : Entry) (hu : u∈S₀) :
    -1≤u.1 ∧ u.1≤1 ∧ -1≤u.2.1 ∧ u.2.1≤1 := by
  simp only [crossoverScalarPositiveEdgeLinearEntries,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with h|h|h|h|h|h|h <;> subst u <;> decide

private theorem sum_list_map_const_mul_real {α : Type*} (s : List α) (a : ℝ) (f : α→ℝ) :
    (s.map fun i ↦ a*f i).sum=a*(s.map f).sum := by
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

private theorem complex_ofReal_list_map_sum {α : Type*} (s : List α) (f : α→ℝ) :
    ((s.map f).sum:ℂ)=(s.map fun i ↦ (f i:ℂ)).sum := by
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons,List.sum_cons, Complex.ofReal_add,ih]

def crossoverCenterPositiveStencilStationary (τ : ℝ) (u v : Entry) : ℂ :=
  ((u.2.2:ℂ)/9*((v.2.2:ℂ)/9))*
    ((τ*(3*Real.sqrt 3/2)^3*crossoverScalarEdgeLagFactor (Real.sqrt 3-2)
      (u.2.1-v.1) (u.1-v.2.1):ℝ):ℂ)

set_option maxHeartbeats 6200000 in
theorem sum_crossoverCenterPositiveStencilStationary (τ : ℝ) :
    ((S₀).map fun u ↦ ((S₀).map fun v ↦ crossoverCenterPositiveStencilStationary τ u v).sum).sum =
      ((τ*crossoverScalarEdgeTraceSquare S₀:ℝ):ℂ) := by
  let s := Real.sqrt 3
  let r := s-2
  let f (u v : Entry) := ((u.2.2*v.2.2:ℚ):ℝ)*crossoverScalarEdgeLagFactor r (u.2.1-v.1) (u.1-v.2.1)
  have hRad : (3*s/2)^3/81=s/8 := by
    have hs : s^2=3 := Real.sq_sqrt (by norm_num)
    have hc : s^3=3*s := by rw [pow_succ,hs,mul_comm]
    nlinarith only [hc]
  have h (u v : Entry) : crossoverCenterPositiveStencilStationary τ u v = ((τ*(s/8*f u v):ℝ):ℂ) := by
    unfold crossoverCenterPositiveStencilStationary f
    have hc := congrArg Complex.ofReal hRad
    push_cast at hc ⊢
    change _ = (τ:ℂ)*((s:ℂ)/8*((u.2.2:ℂ)*(v.2.2:ℂ)*
      (crossoverScalarEdgeLagFactor r (u.2.1-v.1) (u.1-v.2.1):ℂ)))
    rw [← hc]
    unfold r
    ring
  simp only [h,← complex_ofReal_list_map_sum,crossoverScalarEdgeTraceSquare,sum_list_map_const_mul_real]
  rfl

theorem crossoverCenterPositivePair_reference (n : ℕ) (w : ℕ → ℝ) {W : ℝ} (hW : 0≤W)
    (x : (Fin (n+1)→ℝ)×(Fin (n+1)→ℝ)) (h : Fin (n+1)) :
    let b := crossoverRankOneReferenceIncrement w W false x
    (∑ i, (b i:ℂ)*(b (i+h):ℂ))=(crossoverScalarPairLagAverage w W h false false x:ℂ) := by
  intro b
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
  congr 1
  simp only [b,crossoverRankOneReferenceIncrement,crossoverScalarPairLagAverage,div_mul_div_comm,
    ← pow_two,Real.sq_sqrt hW,Finset.sum_div]

set_option maxHeartbeats 12500000 in
theorem tendsto_integral_norm_crossoverCenterPositiveTraceSquareGaussian (l : ℕ→ℕ)
    (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop) {τ : ℝ}
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ∫ x, ‖
      let G := ginibreFlatAugmentedSiteEdge (l n+1) 0
      let b := crossoverRankOneReferenceIncrement (w n) (W n) false x
      ((G⁻¹*crossoverCenterScalarPositiveLinear b)^2).trace-
        ((τ*crossoverScalarEdgeTraceSquare S₀:ℝ):ℂ)‖ ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  intro w ν
  let μ n := Measure.prod (ν n) (ν n)
  let X (u v : Entry) (n : ℕ) (x : (Fin (l n+1)→ℝ)×(Fin (l n+1)→ℝ)) :=
    ((u.2.2:ℂ)/9*((v.2.2:ℂ)/9))*crossoverWeightedPairLagSum (w n) (W n)
      (crossoverCenterScalarPositiveStencilLag (l:=l n) u v) 0 false false x
  let c := crossoverCenterPositiveStencilStationary τ
  have hI (u v : Entry) (n : ℕ) : Integrable (X u v n) (μ n) :=
    (integrable_crossoverWeightedPairLagSum (w n) (W n) (crossoverCenterScalarPositiveStencilLag (l:=l n) u v)
      0 false false).const_mul _
  have hPair (u v : Entry) (hu : u∈S₀) (hv : v∈S₀) :
      Tendsto (fun n ↦ ∫ x, ‖X u v n x-c u v‖ ∂μ n) atTop (𝓝 0) := by
    obtain ⟨hu₀,hu₁,hu₂,hu₃⟩ := mem_positiveStencil_bounds u hu
    obtain ⟨hv₀,hv₁,hv₂,hv₃⟩ := mem_positiveStencil_bounds v hv
    have hb₁ : u.2.1-v.1∈Icc (-2:ℤ) 2 := ⟨by omega,by omega⟩
    have hb₂ : u.1-v.2.1∈Icc (-2:ℤ) 2 := ⟨by omega,by omega⟩
    have h := tendsto_integral_norm_crossoverCenterPositiveStencilLagGaussian l hl W hW hAspect u v hb₁ hb₂
    have h' := h.const_mul (‖(u.2.2:ℂ)/9*((v.2.2:ℂ)/9)‖)
    simp only [mul_zero] at h'
    refine h'.congr fun n ↦ ?_
    simp only [X,c,crossoverCenterPositiveStencilStationary,← mul_sub,norm_mul,integral_const_mul,μ]
    rfl
  let Y (u : Entry) (n : ℕ) (x : (Fin (l n+1)→ℝ)×(Fin (l n+1)→ℝ)) := ((S₀).map fun v ↦ X u v n x).sum
  let d (u : Entry) := ((S₀).map fun v ↦ c u v).sum
  have hSum := tendsto_integral_norm_sub_list_sum_complex μ S₀ Y d
    (fun u _ ↦ .of_forall fun n ↦ integrable_list_sum_complex (μ n) S₀ (fun v ↦ X u v n) (fun v _ ↦ hI u v n))
    (fun u hu ↦ tendsto_integral_norm_sub_list_sum_complex μ S₀ (X u) (c u)
      (fun v _ ↦ .of_forall (hI u v)) (fun v hv ↦ hPair u v hu hv))
  refine hSum.congr' ?_
  filter_upwards [hW.eventually_ge_atTop 0] with n hn
  let G := ginibreFlatAugmentedSiteEdge (l n+1) 0
  have hd : ((S₀).map d).sum=((τ*crossoverScalarEdgeTraceSquare S₀:ℝ):ℂ) :=
    sum_crossoverCenterPositiveStencilStationary τ
  simp only [hd]
  apply integral_congr_ae
  filter_upwards with x
  let b := crossoverRankOneReferenceIncrement (w n) (W n) false x
  have h := trace_sq_ginibreCenterInverse_mul_scalarPositiveLinear b
  change ((G⁻¹*crossoverCenterScalarPositiveLinear b)^2).trace = _ at h
  simp only [b,crossoverCenterPositivePair_reference (l n) (w n) hn x] at h
  rw [h]
  simp only [Y,X,crossoverWeightedPairLagSum,Int.cast_zero,add_zero]

end NHBandPoisson
