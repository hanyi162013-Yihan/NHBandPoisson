module

public import NHBandPoisson.CrossoverCompactFilteredTranspose
public import NHBandPoisson.CrossoverWickChannelOpenGridProduct

/-! Expanding the compact cubic in real innovation coordinates
gives the labeled Wick triples used in the Gaussian block limit. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactScalarContraction (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ)
    (i j : J) : ℝ :=
  crossoverInnovationContraction T w (fun d ↦ (e^d) i) (fun d ↦ (e^d) j)

omit [Fintype J] in
theorem crossoverCompactScalarContraction_symm (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ)
    (i j : J) :
    crossoverCompactScalarContraction e T w i j = crossoverCompactScalarContraction e T w j i := by
  unfold crossoverCompactScalarContraction crossoverInnovationContraction
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    simp only [eq_comm (a := (e^b) i),mul_comm (w b) (w a)]

omit [Fintype J] in
theorem crossoverCompactScalarContraction_shift (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ)
    (i j : J) :
    crossoverCompactScalarContraction e T w (e i) (e j)=crossoverCompactScalarContraction e T w i j := by
  have h (d : ℕ) (i : J) : (e^d) (e i)=e ((e^d) i) :=
    congrArg (fun f : Equiv.Perm J ↦ f i) ((Commute.refl e).pow_left d).eq
  simp only [crossoverCompactScalarContraction,crossoverInnovationContraction,h,Equiv.apply_eq_iff_eq]

omit [Fintype J] in
theorem crossoverCompactScalarContraction_eq_of_cyclic (e : Equiv.Perm J)
    (hCycle : ∀ i j : J, ∃ d : ℕ, (e^d) i=j) (T : Finset ℕ) (w : ℕ→ℝ)
    (i j : J) :
    crossoverCompactScalarContraction e T w i i=crossoverCompactScalarContraction e T w j j ∧
    crossoverCompactScalarContraction e T w (e i) i=crossoverCompactScalarContraction e T w (e j) j := by
  obtain ⟨d,hd⟩ := hCycle i j
  have hShift (d : ℕ) (u v : J) :
      crossoverCompactScalarContraction e T w ((e^d) u) ((e^d) v) =
        crossoverCompactScalarContraction e T w u v := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,crossoverCompactScalarContraction_shift,ih]
  have hComm : (e^d) (e i)=e ((e^d) i) :=
    congrArg (fun f : Equiv.Perm J ↦ f i) ((Commute.refl e).pow_left d).eq
  constructor
  · simpa only [hd] using (hShift d i i).symm
  · simpa only [hComm,hd] using (hShift d (e i) i).symm

omit [Fintype I] [Fintype J] in
theorem crossoverCompactInnovationContraction_eq (e : Equiv.Perm J)
    (T : Finset ℕ) (w : ℕ→ℝ) (i j : J) (a b : I) :
    crossoverInnovationContraction T w (fun d ↦ ((e^d) i,a)) (fun d ↦ ((e^d) j,b)) =
      if a=b then crossoverCompactScalarContraction e T w i j else 0 := by
  unfold crossoverCompactScalarContraction crossoverInnovationContraction
  by_cases h : a=b
  · simp only [h,ite_true,Prod.mk.injEq,and_true]
  · simp only [h,ite_false,Prod.mk.injEq,and_false,Finset.sum_const_zero]

theorem crossoverCompactWickTrace_eq_innovations (H : I→M) (e : Equiv.Perm J)
    (T : Finset ℕ) (w : ℕ→ℝ) (x : J×I→ℝ) (i j l : J) :
    let Y (u : J) (a : I) : ℂ := (crossoverFilteredCoordinate e T w x u a:ℂ)
    let C := crossoverCompactScalarContraction e T w
    crossoverTraceCoordinateCube H (Y i) (Y j) (Y l) (C i j) (C i l) (C j l) =
      ∑ a,∑ b,∑ c,(H a*H b*H c).trace *
        ((∑ d∈T×ˢ(T×ˢT),w d.1*w d.2.1*w d.2.2*
          crossoverWickTriple ![((e^d.1) i,a),((e^d.2.1) j,b),((e^d.2.2) l,c)] x:ℝ):ℂ) := by
  intro Y C
  exact crossoverTraceCoordinateCube_eq_filterWickTriples H T w x
    (fun a d ↦ ((e^d) i,a)) (fun b d ↦ ((e^d) j,b)) (fun c d ↦ ((e^d) l,c))
    (crossoverCompactInnovationContraction_eq e T w i j)
    (crossoverCompactInnovationContraction_eq e T w i l)
    (crossoverCompactInnovationContraction_eq e T w j l)

theorem sum_ginibreAngularLogCubic_im_eq_compactWickInnovations (H : I→M)
    (e : Equiv.Perm J) (hCycle : ∀ i j : J, ∃ d : ℕ, (e^d) i=j)
    (T : Finset ℕ) (w : ℕ→ℝ) (x : J×I→ℝ) (q : ℝ) :
    let X := crossoverCompactFilteredMatrix H e T w x
    let R (i j l : J) := ∑ a,∑ b,∑ c,(H a*H b*H c).trace *
        ((∑ d∈T×ˢ(T×ˢT),w d.1*w d.2.1*w d.2.2*
          crossoverWickTriple ![((e^d.1) i,a),((e^d.2.1) j,b),((e^d.2.2) l,c)] x:ℝ):ℂ)
    (∑ i,(ginibreAngularLogCubic q (X (e i)) (X i)).im) =
      (∑ i,((R (e i) i i).re-(R (e i) (e i) i).re))/54 := by
  intro X R
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
    let : IsEmpty J := h
    simp
  | inr h =>
    let j₀ : J := Classical.choice h
    let C := crossoverCompactScalarContraction e T w
    let v := C j₀ j₀
    let c := C (e j₀) j₀
    let Y (u : J) (a : I) : ℂ := (crossoverFilteredCoordinate e T w x u a:ℂ)
    have hV (i : J) : C i i=v := (crossoverCompactScalarContraction_eq_of_cyclic e hCycle T w i j₀).1
    have hC (i : J) : C (e i) i=c := (crossoverCompactScalarContraction_eq_of_cyclic e hCycle T w i j₀).2
    have hA (i : J) : crossoverTraceCoordinateCube H (Y (e i)) (Y i) (Y i) c c v=R (e i) i i := by
      simpa only [C,← hC i,← hV i] using crossoverCompactWickTrace_eq_innovations H e T w x (e i) i i
    have hB (i : J) :
        crossoverTraceCoordinateCube H (Y (e i)) (Y (e i)) (Y i) v c c=R (e i) (e i) i := by
      simpa only [C,← hC i,← hV (e i)] using crossoverCompactWickTrace_eq_innovations H e T w x (e i) (e i) i
    have hW := sum_ginibreAngularMixedCubic_eq_wickTrace e H Y v c
    dsimp only at hW
    simp only [hA,hB] at hW
    change (∑ i,ginibreAngularMixedCubic (X (e i)) (X i))=∑ i,(R (e i) i i-R (e i) (e i) i) at hW
    rw [← Complex.im_sum,sum_ginibreAngularLogCubic_eq_mixed,hW]
    rw [show Complex.I / 54 = Complex.I*((1/54:ℝ):ℂ) by push_cast; ring,
      mul_assoc,Complex.I_mul_im,Complex.re_ofReal_mul,Complex.re_sum]
    simp only [Complex.sub_re,div_eq_mul_inv,one_mul]
    ring

end NHBandPoisson
