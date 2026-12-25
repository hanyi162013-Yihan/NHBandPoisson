module

public import NHBandPoisson.CrossoverCompactCausalVariation
public import NHBandPoisson.GinibreCyclicAngularWindow

/-! A nested cyclic filter truncated at length (N) is read from
one forward window of length (2N+1). -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k L : ℕ} [NeZero L]
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

def crossoverCompactTruncatedCyclicVariation (a b : ℝ) (N : ℕ) (x : Fin L→V) (i : Fin L) : ℂ :=
  let p : Fin L→Fin L := (finRotate L).symm
  let Y (j : Fin L) := b • ginibreCyclicGeometricSum p a N
    (fun h ↦ crossoverCompactFrobeniusCoordinates k (x h)) j
  let Q (j : Fin L) := b • ginibreCyclicGeometricSum p a N
    (fun h ↦ ginibreAngularBCHCommutator (Y (p h)) (Y h)) j
  crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i))

set_option maxHeartbeats 5100000 in
theorem crossoverCompactTruncatedCyclicVariation_eq_window
    (a b : ℝ) {N : ℕ} (hN : 0<N) (hL : 2*N+1≤L) (x : Fin L→V) (i : Fin L) :
    crossoverCompactTruncatedCyclicVariation a b N x
        (ginibreCyclicWindowIndex hL i (Fin.last (2*N))) =
      crossoverCompactCausalVariation a b N (x ∘ ginibreCyclicWindowIndex hL i) := by
  let p : Fin L→Fin L := (finRotate L).symm
  let L₀ := 2*N+1
  let E := ginibreCyclicWindowIndex hL i
  let z (j : Fin L) := crossoverCompactFrobeniusCoordinates k (x j)
  let Y (j : Fin L) := b • ginibreCyclicGeometricSum p a N z j
  let J (j : Fin L) := ginibreAngularBCHCommutator (Y (p j)) (Y j)
  let Q (j : Fin L) := b • ginibreCyclicGeometricSum p a N J j
  let y := crossoverCompactCausalFilteredMatrix a b N (x ∘ E)
  let c (j : Fin L₀) := ginibreAngularBCHCommutator (y (ginibreLinePrevious j)) (y j)
  let f := crossoverCompactCausalFilteredBCH a b N (x ∘ E)
  have hPrev (j : Fin L₀) (hj : 0<j.val) : p (E j)=E (ginibreLinePrevious j) :=
    ginibreCyclicWindowIndex_prev hL i j hj
  have hY (j : Fin L₀) (hj : N≤j.val+1) : Y (E j)=y j := by
    change b • ginibreCyclicGeometricSum (finRotate L).symm a N z (ginibreCyclicWindowIndex hL i j)=_
    rw [ginibreCyclicGeometricSum_eq_causalWindow hL i a N z j hj]
    rfl
  have hQ (j : Fin L₀) (hj : 2*N-1≤j.val) : Q (E j)=f j := by
    have hJ : N≤j.val+1 := by omega
    change b • ginibreCyclicGeometricSum (finRotate L).symm a N J (ginibreCyclicWindowIndex hL i j)=
      b • ginibreCausalFilterWindow a 0 N c j
    rw [ginibreCyclicGeometricSum_eq_causalWindow hL i a N J j hJ]
    apply congrArg (fun m : M ↦ b • m)
    unfold ginibreCausalFilterWindow
    apply Finset.sum_congr rfl
    intro d hd
    have hdN : d<N := (Finset.mem_Ico.mp hd).2
    have hdj : d≤j.val := by omega
    let r : Fin L₀ := ⟨j.val-d,(Nat.sub_le _ _).trans_lt j.isLt⟩
    have hr : N≤r.val := by dsimp only [r]; omega
    have hr₀ : 0<r.val := hN.trans_le hr
    have hrPrev : N≤(ginibreLinePrevious r).val+1 := by
      change N≤(r.val-1)+1
      omega
    simp only [ginibreCausalLag,ite_eq_left hdj,Function.comp_apply]
    change a^d • J (E r)=a^d • c r
    dsimp only [J,c]
    rw [hPrev r hr₀,hY _ hrPrev,hY r (by omega)]
  let j : Fin L₀ := Fin.last (2*N)
  let j₀ := ginibreLinePrevious j
  have hj : j.val=2*N := rfl
  have hj₀ : j₀.val=2*N-1 := rfl
  change crossoverAngularMixedCubicVariation (Y (p (E j))) (Y (E j)) (-(Q (p (E j)))) (-(Q (E j)))=
    crossoverAngularMixedCubicVariation (y j₀) (y j) (-(f j₀)) (-(f j))
  rw [hPrev j (by omega),hY j₀ (by omega),hY j (by omega),hQ j₀ (by omega),hQ j (by omega)]

theorem sum_crossoverCompactTruncatedCyclicVariation_eq_window
    (a b : ℝ) {N : ℕ} (hN : 0<N) (hL : 2*N+1≤L) (x : Fin L→V) :
    (∑ i,crossoverCompactTruncatedCyclicVariation a b N x i)=
      ∑ i,crossoverCompactCausalVariation a b N (x ∘ ginibreCyclicWindowIndex hL i) := by
  let e := (finCycle (Fin.castLE hL (Fin.last (2*N))) : Fin L≃Fin L)
  have he (i : Fin L) : e i=ginibreCyclicWindowIndex hL i (Fin.last (2*N)) := by
    simp only [e,ginibreCyclicWindowIndex,finCycle_apply,add_comm]
  let f := crossoverCompactTruncatedCyclicVariation a b N x
  change (∑ i,f i)=_
  rw [← Equiv.sum_comp e f]
  exact Finset.sum_congr rfl fun i _ ↦ (congrArg f (he i)).trans
    (crossoverCompactTruncatedCyclicVariation_eq_window a b hN hL x i)

end NHBandPoisson
