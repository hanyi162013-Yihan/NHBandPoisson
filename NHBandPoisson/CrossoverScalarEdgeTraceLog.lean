module

public import NHBandPoisson.CrossoverScalarEdgeTraceSquare

/-! Scalar stationary quadratic coefficient in the edge trace-log
expansion at the flat frame. -/

@[expose] public noncomputable section

open Asymptotics Filter
open scoped Topology

namespace NHBandPoisson

/-- The quadratic coefficients on the two diagonal entries and the
off-diagonal entry of nine times the positive two-edge kernel. -/
def crossoverScalarPositiveEdgeQuadratic (p x : ℝ) : ℝ × ℝ × ℝ :=
  let a := (p-x)/3
  let b := (p-x)^2/9-(p^2+x^2)/6
  (2*b+x*a+x^2/2,(b+(x-p/2)*a+(x-p/2)^2/2,2*b+(2*x-p)*a+x^2-p*x+p^2/2))

/-- Evaluation of a homogeneous quadratic against the adjacent
stationary covariance with variance `v` and lag-one correlation `r`. -/
def crossoverScalarEdgeQuadraticMean (v r : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  v*(f 1 0+f 0 1+r*(f 1 1-f 1 0-f 0 1))

def crossoverScalarPositiveEdgeSecondTrace (v r g : ℝ) : ℝ :=
  g*(crossoverScalarEdgeQuadraticMean v r (fun p x ↦ (crossoverScalarPositiveEdgeQuadratic p x).1)+
    crossoverScalarEdgeQuadraticMean v r (fun p x ↦ (crossoverScalarPositiveEdgeQuadratic p x).2.2)+
    2*r*crossoverScalarEdgeQuadraticMean v r (fun p x ↦ (crossoverScalarPositiveEdgeQuadratic p x).2.1))

def crossoverScalarAngularEdgeSecondTrace (v r g : ℝ) : ℝ :=
  -(v/2)*g*(2+r)

theorem crossoverScalarPositiveEdgeSecondTrace_eq (v r g : ℝ) :
    crossoverScalarPositiveEdgeSecondTrace v r g = g*v*(2/9-19*r/36-4*r^2/9) := by
  unfold crossoverScalarPositiveEdgeSecondTrace crossoverScalarEdgeQuadraticMean
    crossoverScalarPositiveEdgeQuadratic
  dsimp only
  ring

theorem crossoverScalarEdgeSecondTrace_critical :
    let s := Real.sqrt 3
    let v := 3*s/2
    let r := s-2
    let g := 1/(2*s)
    crossoverScalarPositiveEdgeSecondTrace v r g+crossoverScalarAngularEdgeSecondTrace v r g =
      -11/8+9*s/16 := by
  intro s v r g
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hgv : g*v=3/4 := by
    unfold g v
    field_simp [hs₀.ne']
    norm_num
  rw [crossoverScalarPositiveEdgeSecondTrace_eq,crossoverScalarAngularEdgeSecondTrace]
  calc
    _ = g*v*(2/9-19*r/36-4*r^2/9-(2+r)/2) := by ring
    _ = _ := by rw [hgv]; unfold r; nlinarith only [hs]

theorem crossoverScalarEdgeTraceLogQuadratic_critical :
    let s := Real.sqrt 3
    let v := 3*s/2
    let r := s-2
    let g := 1/(2*s)
    (crossoverScalarPositiveEdgeSecondTrace v r g+crossoverScalarAngularEdgeSecondTrace v r g) -
      (crossoverScalarEdgeTraceSquare crossoverScalarPositiveEdgeLinearEntries -
        crossoverScalarEdgeTraceSquare crossoverScalarAngularEdgeLinearEntries)/2 = -(1:ℝ)/2 := by
  intro s v r g
  have hSecond : crossoverScalarPositiveEdgeSecondTrace v r g+crossoverScalarAngularEdgeSecondTrace v r g =
      -11/8+9*s/16 := crossoverScalarEdgeSecondTrace_critical
  rw [hSecond,crossoverScalarPositiveEdgeTraceSquare_eq,crossoverScalarAngularEdgeTraceSquare_eq]
  change (-11/8+9*s/16)-(-19/8+15*s/8-(-5/8+3*s/4))/2 = -(1:ℝ)/2
  ring

private def scalarEdgeTaylorPolynomial (a b c t : ℝ) : ℝ := a+b*t+c*t^2

private theorem scalarEdge_exp_taylor (a : ℝ) :
    (fun t ↦ Real.exp (a*t)-scalarEdgeTaylorPolynomial 1 a (a^2/2) t)
      =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
  have hc : Continuous (fun t : ℝ ↦ a*t) := continuous_const.mul continuous_id
  have ha : Tendsto (fun t : ℝ ↦ a*t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (hc.continuousAt (x:=0)).tendsto
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto ha
  have hSq : (fun t : ℝ ↦ (a*t)^2) =O[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    simpa only [mul_pow] using isBigO_const_mul_self (a^2) (fun t : ℝ ↦ t^2) (𝓝 (0:ℝ))
  refine (h.trans_isBigO hSq).congr_left ?_
  intro t
  simp only [Function.comp_apply,scalarEdgeTaylorPolynomial]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  norm_num [Nat.factorial,mul_pow]
  ring

set_option maxHeartbeats 3800000 in
private theorem scalarEdge_quotient_taylor (n d : ℝ → ℝ) (a b c u v : ℝ)
    (hCont : ContinuousAt d 0) (hPos : ∀ t, 0 < d t)
    (hn : (fun t ↦ n t-scalarEdgeTaylorPolynomial a b c t) =o[𝓝 (0:ℝ)] (fun t ↦ t^2))
    (hd : (fun t ↦ d t-scalarEdgeTaylorPolynomial 1 u v t) =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) :
    (fun t ↦ n t/d t-scalarEdgeTaylorPolynomial a (b-a*u) (c-b*u+a*(u^2-v)) t)
      =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
  let b₀ := b-a*u
  let c₀ := c-b*u+a*(u^2-v)
  let N := scalarEdgeTaylorPolynomial a b c
  let D := scalarEdgeTaylorPolynomial 1 u v
  let Q := scalarEdgeTaylorPolynomial a b₀ c₀
  have hQ : Continuous Q := by unfold Q scalarEdgeTaylorPolynomial; fun_prop
  have hQO : Q =O[𝓝 (0:ℝ)] (fun _ ↦ (1:ℝ)) := hQ.continuousAt.tendsto.isBigO_one ℝ
  have hInv : ContinuousAt (fun t ↦ (d t)⁻¹) (0:ℝ) := hCont.inv₀ (hPos 0).ne'
  have hInvO : (fun t ↦ (d t)⁻¹) =O[𝓝 (0:ℝ)] (fun _ ↦ (1:ℝ)) := hInv.tendsto.isBigO_one ℝ
  have hR3 : (fun t : ℝ ↦ t^3) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := isLittleO_pow_pow (by decide)
  have hR4 : (fun t : ℝ ↦ t^4) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := isLittleO_pow_pow (by decide)
  have hPoly : (fun t ↦ N t-Q t*D t) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    refine ((hR3.const_mul_left (-(b₀*v+c₀*u))).sub (hR4.const_mul_left (c₀*v))).congr_left ?_
    intro t
    unfold N Q D b₀ c₀ scalarEdgeTaylorPolynomial
    ring
  have hQD : (fun t ↦ Q t*(d t-D t)) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    simpa only [Pi.mul_apply,one_mul] using hQO.mul_isLittleO hd
  have hRem : (fun t ↦ n t-Q t*d t) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    refine ((hn.sub hQD).add hPoly).congr_left ?_
    intro t
    change n t-N t-Q t*(d t-D t)+(N t-Q t*D t) = _
    ring
  have hScaled : (fun t ↦ (n t-Q t*d t)*(d t)⁻¹) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    simpa only [Pi.mul_apply,mul_one] using hRem.mul_isBigO hInvO
  refine hScaled.congr_left ?_
  intro t
  field_simp [(hPos t).ne']
  change n t-Q t*d t = n t-d t*Q t
  ring

set_option maxHeartbeats 5200000 in
theorem crossoverScalarPositiveEdgeQuadratic_taylor (p x : ℝ) :
    let d (t : ℝ) := (Real.exp (-p*t)+1+Real.exp (x*t))/3
    let Q := crossoverScalarPositiveEdgeQuadratic p x
    ((fun t ↦ (1+Real.exp (x*t))/d t-(2+((2*p+x)/3)*t+Q.1*t^2))
        =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) ∧
      ((fun t ↦ Real.exp ((x-p/2)*t)/d t-(1+(2*x/3-p/6)*t+Q.2.1*t^2))
        =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) ∧
      ((fun t ↦ (Real.exp (x*t)+Real.exp ((x-p)*t))/d t-(2+((4*x-p)/3)*t+Q.2.2*t^2))
        =o[𝓝 (0:ℝ)] (fun t ↦ t^2)) := by
  intro d Q
  let u := (x-p)/3
  let v := (p^2+x^2)/6
  have hCont : ContinuousAt d 0 := by
    unfold d
    fun_prop
  have hPos (t : ℝ) : 0 < d t := by unfold d; positivity
  have hd : (fun t ↦ d t-scalarEdgeTaylorPolynomial 1 u v t) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    refine (((scalarEdge_exp_taylor (-p)).add (scalarEdge_exp_taylor x)).const_mul_left (1/3:ℝ)).congr_left ?_
    intro t
    unfold d u v scalarEdgeTaylorPolynomial
    ring
  have hn₀ : (fun t ↦ 1+Real.exp (x*t)-scalarEdgeTaylorPolynomial 2 x (x^2/2) t) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    refine (scalarEdge_exp_taylor x).congr_left ?_
    intro t
    unfold scalarEdgeTaylorPolynomial
    ring
  have hn₁ : (fun t ↦ Real.exp (x*t)+Real.exp ((x-p)*t)-
      scalarEdgeTaylorPolynomial 2 (2*x-p) (x^2-p*x+p^2/2) t) =o[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    refine ((scalarEdge_exp_taylor x).add (scalarEdge_exp_taylor (x-p))).congr_left ?_
    intro t
    unfold scalarEdgeTaylorPolynomial
    ring
  refine ⟨(scalarEdge_quotient_taylor _ d 2 x _ u v hCont hPos hn₀ hd).congr_left ?_,
    (scalarEdge_quotient_taylor _ d 1 (x-p/2) _ u v hCont hPos
      (scalarEdge_exp_taylor (x-p/2)) hd).congr_left ?_,
    (scalarEdge_quotient_taylor _ d 2 (2*x-p) _ u v hCont hPos hn₁ hd).congr_left ?_⟩
  all_goals
    intro t
    unfold scalarEdgeTaylorPolynomial Q crossoverScalarPositiveEdgeQuadratic u v
    dsimp only
    ring

end NHBandPoisson
