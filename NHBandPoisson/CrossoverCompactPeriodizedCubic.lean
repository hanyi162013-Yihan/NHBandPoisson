module

public import NHBandPoisson.CrossoverCompactCubicTemporalSum

/-! The finite-ring cubic covariance sum reduces to two geometric
sums and terms with powers tending to zero as the circumference grows. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

def crossoverCompactPeriodizedAR (r : ℝ) (L h : ℕ) : ℝ :=
  r^h+r^(L-h)

def crossoverCompactPeriodizedCubicCrossing (r : ℝ) (n : ℕ) : ℝ :=
  let x := crossoverCompactPeriodizedAR r (n+1)
  crossoverCompactCubicCrossing (x 0) (x 1) (x 1) (x 0)+
    ∑ h∈Finset.range n,crossoverCompactCubicCrossing (x (h+1)) (x (h+2)) (x h) (x (h+1))

private theorem sum_range_reflect_succ (n : ℕ) (f : ℕ→ℝ) :
    (∑ h∈Finset.range n,f (n-h))=∑ h∈Finset.range n,f (h+1) := by
  conv_rhs => rw [← Finset.sum_range_reflect (fun h ↦ f (h+1)) n]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hlt := Finset.mem_range.mp hh
  congr 1
  omega

theorem crossoverCompactPeriodizedCubicCrossing_eq (r : ℝ) (hr : r≠0) (n : ℕ) :
    let x := crossoverCompactPeriodizedAR r (n+1)
    let S := ∑ h∈Finset.range n,r^(h+1)
    let P := ∑ h∈Finset.range n,(r^3)^(h+1)
    let e := r+r⁻¹
    crossoverCompactPeriodizedCubicCrossing r n=
      crossoverCompactCubicCrossing (x 0) (x 1) (x 1) (x 0)+
        (12-6*e)*(2*P+6*r^(n+1)*S)+(8-2*e)*r^(n-1)*(1-r^2)^2*(2*S) := by
  intro x S P e
  unfold crossoverCompactPeriodizedCubicCrossing
  dsimp only
  have hLag (h : ℕ) (hh : h∈Finset.range n) :
      crossoverCompactCubicCrossing (x (h+1)) (x (h+2)) (x h) (x (h+1))=
        (12-6*e)*(x (h+1))^3+(8-2*e)*(r^(n-1)*(1-r^2)^2)*x (h+1) := by
    have hlt := Finset.mem_range.mp hh
    let a := r^h
    let b := r^(n-h-1)
    have hab : a*b=r^(n-1) := by dsimp only [a,b]; rw [← pow_add]; congr 1; omega
    have h₀ : x h=a+r^2*b := by
      change r^h+r^(n+1-h)=_
      rw [show n+1-h=2+(n-h-1) by omega,pow_add]
    have h₁ : x (h+1)=r*(a+b) := by
      change r^(h+1)+r^(n+1-(h+1))=_
      rw [pow_succ,show n+1-(h+1)=n-h-1+1 by omega,pow_succ]
      dsimp only [a,b]
      ring
    have h₂ : x (h+2)=r^2*a+b := by
      change r^(h+2)+r^(n+1-(h+2))=_
      rw [pow_add,show n+1-(h+2)=n-h-1 by omega]
      dsimp only [a,b]
      ring
    have hSum : x (h+2)+x h=e*x (h+1) := by
      rw [h₀,h₁,h₂]
      dsimp only [e]
      field_simp [hr]
      ring
    have hProd : x (h+2)*x h=(x (h+1))^2+r^(n-1)*(1-r^2)^2 := by
      rw [h₀,h₁,h₂,← hab]
      ring
    have hGeneral (u v w : ℝ) :
        crossoverCompactCubicCrossing u v w u=4*u^3+(8*u-2*(v+w))*(v*w)-4*u^2*(v+w) := by
      unfold crossoverCompactCubicCrossing
      ring
    rw [hGeneral,hSum,hProd]
    ring
  rw [Finset.sum_congr rfl hLag,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hXSum : (∑ h∈Finset.range n,x (h+1))=2*S := by
    change (∑ h∈Finset.range n,(r^(h+1)+r^(n+1-(h+1))))=_
    simp_rw [show ∀ h,n+1-(h+1)=n-h from fun h ↦ by omega]
    rw [Finset.sum_add_distrib,sum_range_reflect_succ n (fun t ↦ r^t)]
    change S+S=2*S
    ring
  have hXCube : (∑ h∈Finset.range n,(x (h+1))^3)=2*P+6*r^(n+1)*S := by
    have h (h : ℕ) (hh : h∈Finset.range n) :
        (x (h+1))^3=(r^3)^(h+1)+(r^3)^(n-h)+(3*r^(n+1))*x (h+1) := by
      have hlt := Finset.mem_range.mp hh
      have hab : r^(h+1)*r^(n-h)=r^(n+1) := by rw [← pow_add]; congr 1; omega
      conv_lhs => change (r^(h+1)+r^(n+1-(h+1)))^3
      change (r^(h+1)+r^(n+1-(h+1)))^3 =
        (r^3)^(h+1)+(r^3)^(n-h)+(3*r^(n+1))*(r^(h+1)+r^(n+1-(h+1)))
      rw [show n+1-(h+1)=n-h by omega,← hab,← pow_mul,← pow_mul,
        Nat.mul_comm 3 (h+1),Nat.mul_comm 3 (n-h),pow_mul,pow_mul]
      ring
    rw [Finset.sum_congr rfl h,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hXSum,
      sum_range_reflect_succ n (fun t ↦ (r^3)^t)]
    change P+P+(3*r^(n+1))*(2*S)=_
    ring
  rw [hXSum,hXCube]
  ring

end NHBandPoisson
