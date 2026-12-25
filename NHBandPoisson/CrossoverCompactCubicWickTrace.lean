module

public import NHBandPoisson.GinibreAngularMixedCubic
public import NHBandPoisson.CrossoverWickTripleExpansion

/-! In a stationary matrix-coordinate Gaussian reference, the linear
contractions of the exchange-odd compact cubic cancel around the ring. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverTraceCoordinateMatrix (H : I→M) (x : I→ℂ) : M :=
  ∑ i,x i • H i

def crossoverTraceCoordinateCube (H : I→M) (x y z : I→ℂ) (a b c : ℂ) : ℂ :=
  ∑ i,∑ j,∑ l,(H i*H j*H l).trace*
    (x i*y j*z l-((if i=j then a*z l else 0)+(if i=l then b*y j else 0)+
      (if j=l then c*x i else 0)))

set_option maxHeartbeats 10500000 in
theorem crossoverTraceCoordinateCube_eq (H : I→M) (x y z : I→ℂ) (a b c : ℂ) :
    let X := crossoverTraceCoordinateMatrix H x
    let Y := crossoverTraceCoordinateMatrix H y
    let Z := crossoverTraceCoordinateMatrix H z
    let S := ∑ i,H i*H i
    crossoverTraceCoordinateCube H x y z a b c=
      (X*Y*Z).trace-(a*(S*Z).trace+b*(S*Y).trace+c*(S*X).trace) := by
  intro X Y Z S
  classical
  let T (i j l : I) := (H i*H j*H l).trace
  have hTrace (f : I→ℂ) : (S*crossoverTraceCoordinateMatrix H f).trace =
      ∑ i,∑ j,T i i j*f j := by
    unfold S crossoverTraceCoordinateMatrix
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,
      smul_eq_mul,T]
    simp_rw [mul_comm (f _),Finset.sum_mul]
    exact Finset.sum_comm
  have hComm₁ (i j : I) : T i j i=T i i j := by
    unfold T
    rw [Matrix.trace_mul_comm (H i*H j) (H i),← Matrix.mul_assoc]
  have hComm₂ (i j : I) : T i j j=T j j i := by
    unfold T
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  have hMat : X*Y*Z=∑ i,∑ j,∑ l,(x i*y j*z l) • (H i*H j*H l) := by
    unfold X crossoverTraceCoordinateMatrix
    rw [Matrix.sum_mul,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold Y crossoverTraceCoordinateMatrix
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold Z crossoverTraceCoordinateMatrix
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [Matrix.mul_assoc]
    congr 1
    ring
  have hXYZ : (X*Y*Z).trace=∑ i,∑ j,∑ l,T i j l*(x i*y j*z l) := by
    rw [hMat]
    simp only [Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,T]
    simp only [mul_comm (x _*y _*z _)]
  have h12 : (∑ i,∑ j,∑ l,T i j l*(if i=j then a*z l else 0))=a*(S*Z).trace := by
    rw [hTrace]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  have h13 : (∑ i,∑ j,∑ l,T i j l*(if i=l then b*y j else 0))=b*(S*Y).trace := by
    rw [hTrace]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,hComm₁]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h23 : (∑ i,∑ j,∑ l,T i j l*(if j=l then c*x i else 0))=c*(S*X).trace := by
    rw [hTrace]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hComm₂]
    ring
  unfold crossoverTraceCoordinateCube
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  change _=_-(a*(S*Z).trace+b*(S*Y).trace+c*(S*X).trace)
  rw [← hXYZ, h12,h13,h23]

/-- The first-order part of the mixed angular cubic is a difference of
consecutive traces. This uses shared contractions at the two sites. -/
theorem ginibreAngularMixedCubic_eq_wickTrace {k : ℕ} (H : I→Matrix (Fin k) (Fin k) ℂ)
    (x y : I→ℂ) (v c : ℂ) :
    let X := crossoverTraceCoordinateMatrix H x
    let Y := crossoverTraceCoordinateMatrix H y
    let S := ∑ i,H i*H i
    ginibreAngularMixedCubic X Y=
      crossoverTraceCoordinateCube H x y y c c v-
      crossoverTraceCoordinateCube H x x y v c c+
      (v-2*c)*((S*X).trace-(S*Y).trace) := by
  intro X Y S
  rw [crossoverTraceCoordinateCube_eq,crossoverTraceCoordinateCube_eq]
  change ((X*Y^2-X^2*Y).trace)=_
  simp only [pow_two,← Matrix.mul_assoc,Matrix.trace_sub]
  ring

theorem sum_ginibreAngularMixedCubic_eq_wickTrace (p : J≃J) (H : I→M)
    (x : J→I→ℂ) (v c : ℂ) :
    let X (i : J) := crossoverTraceCoordinateMatrix H (x i)
    (∑ i,ginibreAngularMixedCubic (X (p i)) (X i)) =
      ∑ i,(crossoverTraceCoordinateCube H (x (p i)) (x i) (x i) c c v-
        crossoverTraceCoordinateCube H (x (p i)) (x (p i)) (x i) v c c) := by
  intro X
  let S := ∑ i,H i*H i
  have h (i : J) : ginibreAngularMixedCubic (X (p i)) (X i)=
      crossoverTraceCoordinateCube H (x (p i)) (x i) (x i) c c v-
      crossoverTraceCoordinateCube H (x (p i)) (x (p i)) (x i) v c c+
      (v-2*c)*((S*X (p i)).trace-(S*X i).trace) :=
    ginibreAngularMixedCubic_eq_wickTrace H (x (p i)) (x i) v c
  simp_rw [h]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [p.sum_comp (fun i ↦ (S*X i).trace),sub_self,mul_zero,add_zero]

theorem crossoverTraceCoordinateCube_eq_filterWickTriples
    {A : Type*} [Fintype A] [DecidableEq A]
    (H : I→M) (S : Finset ℕ) (w : ℕ→ℝ) (x : A→ℝ) (u v z : I→ℕ→A)
    {a b c : ℝ}
    (h12 : ∀ i j,crossoverInnovationContraction S w (u i) (v j)=if i=j then a else 0)
    (h13 : ∀ i j,crossoverInnovationContraction S w (u i) (z j)=if i=j then b else 0)
    (h23 : ∀ i j,crossoverInnovationContraction S w (v i) (z j)=if i=j then c else 0) :
    let U (i : I) : ℂ := (∑ d∈S,w d*x (u i d):ℝ)
    let V (i : I) : ℂ := (∑ d∈S,w d*x (v i d):ℝ)
    let Z (i : I) : ℂ := (∑ d∈S,w d*x (z i d):ℝ)
    crossoverTraceCoordinateCube H U V Z a b c=
      ∑ i,∑ j,∑ l,(H i*H j*H l).trace*
        ((∑ d∈S×ˢ(S×ˢS),w d.1*w d.2.1*w d.2.2*
          crossoverWickTriple ![u i d.1,v j d.2.1,z l d.2.2] x:ℝ):ℂ) := by
  intro U V Z
  unfold crossoverTraceCoordinateCube
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_crossoverWickTriple_innovations,h12,h13,h23]
  simp only [U,V,Z,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
  split_ifs <;> simp

end NHBandPoisson
