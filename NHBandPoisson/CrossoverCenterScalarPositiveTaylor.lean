module

public import NHBandPoisson.CrossoverCenterEdgeFlavorSplit
public import NHBandPoisson.CrossoverScalarEdgeTraceLog

/-! The local scalar Taylor jets assemble into the actual finite
center site-edge operator along a positive logarithmic direction. -/

@[expose] public noncomputable section

open Asymptotics Filter Matrix
open scoped Topology Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

/-- The three distinct entries of nine times one local positive edge
block, kept through degree two in the real path parameter. -/
def crossoverCenterScalarPositiveLocalTaylor (p x t : ℝ) : ℝ × ℝ × ℝ :=
  let Q := crossoverScalarPositiveEdgeQuadratic p x
  (2+((2*p+x)/3)*t+Q.1*t^2, 1+(2*x/3-p/6)*t+Q.2.1*t^2, 2+((4*x-p)/3)*t+Q.2.2*t^2)

private theorem crossoverCenterScalarPositiveLocal_taylor (p x : ℝ) :
    let u (t : ℝ) := Real.exp (-p*t/2)
    let v (t : ℝ) := Real.exp (x*t/2)
    let d (t : ℝ) := 3*((u t)^2+1+(v t)^2)
    let Q (t : ℝ) := crossoverCenterScalarPositiveLocalTaylor p x t
    ((fun t ↦ (1+(v t)^2)/d t - (Q t).1/9) =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) ∧
    ((fun t ↦ u t*(v t)^2/d t - (Q t).2.1/9) =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) ∧
    ((fun t ↦ (v t)^2*(1+(u t)^2)/d t - (Q t).2.2/9) =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) := by
  intro u v d Q
  have hu (t : ℝ) : (u t)^2=Real.exp (-p*t) := by
    unfold u
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hv (t : ℝ) : (v t)^2=Real.exp (x*t) := by
    unfold v
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have huv (t : ℝ) : u t*(v t)^2=Real.exp ((x-p/2)*t) := by
    rw [hv]
    unfold u
    rw [← Real.exp_add]
    congr 1
    ring
  have hM (t : ℝ) : (v t)^2*(1+(u t)^2)=Real.exp (x*t)+Real.exp ((x-p)*t) := by
    rw [hu,hv,mul_add,mul_one,← Real.exp_add]
    congr 2
    ring
  obtain ⟨h₁,h₂,h₃⟩ := crossoverScalarPositiveEdgeQuadratic_taylor p x
  refine ⟨(h₁.const_mul_left (1/9:ℝ)).congr_left ?_,
    (h₂.const_mul_left (1/9:ℝ)).congr_left ?_, (h₃.const_mul_left (1/9:ℝ)).congr_left ?_⟩
  · intro t
    simp only [d, Q, crossoverCenterScalarPositiveLocalTaylor, hu,hv]
    field_simp [show Real.exp (-p*t)+1+Real.exp (x*t) ≠ 0 by positivity]
    ring
  · intro t
    simp only [d,Q,crossoverCenterScalarPositiveLocalTaylor]
    rw [huv,hu,hv]
    field_simp [show Real.exp (-p*t)+1+Real.exp (x*t) ≠ 0 by positivity]
    ring
  · intro t
    simp only [d,Q,crossoverCenterScalarPositiveLocalTaylor]
    rw [hM,hu,hv]
    field_simp [show Real.exp (-p*t)+1+Real.exp (x*t) ≠ 0 by positivity]
    ring

def crossoverCenterScalarPositiveTaylor (b : J → ℝ) (t : ℝ) : Matrix S S ℂ :=
  let Q (i : J) := crossoverCenterScalarPositiveLocalTaylor (b (prev i)) (b i) t
  fun i j ↦ match i,j with
  | .inl i,.inl j => if i=j then 1 else 0
  | .inl _,.inr _ => 0
  | .inr _,.inl _ => 0
  | .inr i,.inr j =>
      (if i=j then (((Q (next i)).1+(Q i).2.2)/9:ℝ) else 0)+
      (if j=next i then ((Q j).2.1/9:ℝ) else 0)+
      (if j=prev i then ((Q i).2.1/9:ℝ) else 0)

theorem crossoverCenterScalarSiteEdge_positive_taylor (b : J → ℝ) (i j : S) :
    (fun t ↦ (crossoverCenterScalarSiteEdge
        (fun m ↦ Real.exp (-b (prev m)*t/2)) (fun m ↦ Real.exp (b m*t/2)) (fun _ ↦ 1)) i j -
      crossoverCenterScalarPositiveTaylor b t i j) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
  cases i <;> cases j
  all_goals
    try { simp only [crossoverCenterScalarSiteEdge, crossoverCenterScalarPositiveTaylor, sub_self];
          exact isLittleO_zero _ _ }
  rename_i i j
  let u (m : J) (t : ℝ) := Real.exp (-b (prev m)*t/2)
  let v (m : J) (t : ℝ) := Real.exp (b m*t/2)
  let D (m : J) (t : ℝ) := 3*((u m t)^2+1+(v m t)^2)
  let Q (m : J) (t : ℝ) := crossoverCenterScalarPositiveLocalTaylor (b (prev m)) (b m) t
  let W₁ (m : J) (t : ℝ) := (1+(v m t)^2)/D m t-(Q m t).1/9
  let W₂ (m : J) (t : ℝ) := u m t*(v m t)^2/D m t-(Q m t).2.1/9
  let W₃ (m : J) (t : ℝ) := (v m t)^2*(1+(u m t)^2)/D m t-(Q m t).2.2/9
  have hLocal (m : J) : (W₁ m =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) ∧
      (W₂ m =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) ∧ (W₃ m =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) :=
    crossoverCenterScalarPositiveLocal_taylor (b (prev m)) (b m)
  let U (t : ℝ) := if i=j then W₁ (next i) t+W₃ i t else 0
  let V (t : ℝ) := if j=next i then W₂ j t else 0
  let W (t : ℝ) := if j=prev i then W₂ i t else 0
  have hU : U =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    by_cases h : i=j
    · simpa only [U,h,ite_true] using ((hLocal (next i)).1.add (hLocal i).2.2)
    · simp only [U,h,ite_false]
      exact isLittleO_zero _ _
  have hV : V =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    by_cases h : j=next i
    · simpa only [V,h,ite_true] using (hLocal j).2.1
    · simp only [V,h,ite_false]
      exact isLittleO_zero _ _
  have hW : W =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    by_cases h : j=prev i
    · simpa only [W,h,ite_true] using (hLocal i).2.1
    · simp only [W,h,ite_false]
      exact isLittleO_zero _ _
  have h := (hU.add hV).add hW
  have hc : (fun t ↦ ((U t+V t+W t:ℝ):ℂ)) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    apply isLittleO_norm_left.mp
    simpa only [Pi.add_apply,Complex.norm_real] using isLittleO_norm_left.mpr h
  refine hc.congr_left ?_
  intro t
  simp only [U,V,W,W₁,W₂,W₃,D,Q,u,v,crossoverCenterScalarSiteEdge,
    crossoverCenterScalarPositiveTaylor, mul_one, Complex.ofReal_add, Complex.ofReal_div]
  split_ifs <;> push_cast <;> ring

theorem crossoverScalarPositiveEdgeTraceLogQuadratic_critical :
    let s := Real.sqrt 3
    let v := 3*s/2
    let r := s-2
    let g := 1/(2*s)
    crossoverScalarPositiveEdgeSecondTrace v r g -
      crossoverScalarEdgeTraceSquare crossoverScalarPositiveEdgeLinearEntries/2 = -(3:ℝ)/16 := by
  intro s v r g
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hSum := crossoverScalarEdgeSecondTrace_critical
  have hAng : crossoverScalarAngularEdgeSecondTrace v r g = -(3*s)/8 := by
    unfold crossoverScalarAngularEdgeSecondTrace v r g
    have h : (Real.sqrt 3:ℝ)≠0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp only [s]
    field_simp [h]
    nlinarith only [hs]
  rw [crossoverScalarPositiveEdgeTraceSquare_eq]
  change crossoverScalarPositiveEdgeSecondTrace v r g + crossoverScalarAngularEdgeSecondTrace v r g =
    -11/8+9*s/16 at hSum
  change crossoverScalarPositiveEdgeSecondTrace v r g - (-19/8+15*s/8)/2=_
  linarith only [hSum,hAng]

end NHBandPoisson
