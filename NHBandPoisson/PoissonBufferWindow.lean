module

public import NHBandPoisson.PoissonBufferCondition
public import NHBandPoisson.PoissonBufferWitnessFactor

/-! A conditioned window with two boundary fluxes at most half the width.
The boundary marks only need to be positive in the original table. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem probeBuffer_normalizer_lower (hW : 2≤W) (r : Fin (n+1)) (b : Bool)
    (κ : OpenPathEdgeAssignment n) (q D : ℝ) (hq : 0≤q) (hq' : q<1)
    (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ a, |y a|≤D)
    (e f : Fin n) (hef : e.val+2 ≤ f.val) (hr : r∉growingDensityPinnedWindowBetween e f)
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (he : x.2 e.castSucc e.succ ≤ W/2) (hf : x.2 f.castSucc f.succ ≤ W/2)
    (hb : 1 ≤ (W-kernelBalancedLevel W q)/3)
    (hpos : 0 < growingDensityPinnedFixedSignTableWeight W r b κ q y x) :
    let R := growingDensityPinnedWindowBetween e f
    probeBufferDenom W D R.card ≤
      ∑ z∈growingDensityPinnedExteriorFiber W r R x,growingDensityPinnedWindowWeight W r b κ q y R z := by
  intro R
  let v := probeBufferWitness W r q e f x
  have hv := probeBufferWitness_feasible (by omega : 0<W) r q hq hq' e f hef hr x hx he hf
  have hEnd (i : Fin (n+1)) (hi : i=e.succ ∨ i=f.castSucc) : v.1 i=0 := by
    have hI : i∈growingDensityPinnedWindowBetween e f := by
      rcases hi with h|h <;> subst i <;> simp only [mem_growingDensityPinnedWindowBetween,
        Fin.val_succ,Fin.val_castSucc] <;> omega
    simp only [v,probeBufferWitness,ite_eq_left hI,ite_eq_left hi]
  have hRef := probeBuffer_reference_lower (by omega : 0<W) r hq hq' e f hr x v hv hEnd
    (probeBufferWitness_eq_window W r q e f x)
  have hFac := probeBufferWitness_factor_lower hW r b κ q D hq hq' hD y hy e f hef hr x hx he hf hb hpos
  have hv' : v∈growingDensityPinnedExteriorFiber W r R x := by
    rw [mem_growingDensityPinnedExteriorFiber]
    exact ⟨hv,probeBufferWitness_exterior W r q e f x hx⟩
  have hR : 0 < R.card := Finset.card_pos.mpr ⟨e.succ,
    mem_growingDensityPinnedWindowBetween.mpr (by simp only [Fin.val_succ]; omega)⟩
  have hW1 : (1:ℝ)≤W := by exact_mod_cast (show 1≤W by omega)
  have hMark : (1/(W:ℝ))^(3*R.card) ≤
      (1/(W:ℝ))^((growingDensityPinnedWindowMarkedEdges κ R).card+1) :=
    pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr hW1)
      (by have := growingDensityPinnedWindowMarkedEdges_card_le κ R; omega)
  refine le_trans ?_ (Finset.single_le_sum (f:=growingDensityPinnedWindowWeight W r b κ q y R)
    (fun z hz ↦ probeBuffer_weight_nonneg hW r b κ q D hq hq'.le hD y hy R z
      ((mem_growingDensityPinnedExteriorFiber W r R x z).mp hz).1) hv')
  have hA := (mul_le_mul_of_nonneg_right hMark (show 0 ≤ (Real.exp (-3*D)/3)^R.card by positivity)).trans hFac
  have hB := (probeBufferBase_bounds W).1
  refine le_trans ?_ (mul_le_mul hRef hA (by positivity) ((by positivity :
    0≤probeBufferBase W ^ R.card * Real.exp (-(8*(W:ℝ)))).trans hRef))
  unfold probeBufferDenom probeBufferUnit
  rw [mul_pow,mul_pow,← pow_mul]
  exact le_of_eq (by ring)

def probeBufferCuts (W : ℕ) (e f : Fin n) (x : KernelFullTable n) : Prop :=
  x.2 e.castSucc e.succ ≤ W/2 ∧ x.2 f.castSucc f.succ ≤ W/2

instance (W : ℕ) (e f : Fin n) : DecidablePred (probeBufferCuts W e f) := fun x ↦ by
  unfold probeBufferCuts
  infer_instance

def probeBufferEvent (W : ℕ) (q ε : ℝ) (e f : Fin n) (x : KernelFullTable n) : Prop :=
  probeBufferCuts W e f x ∧ ∀ i : ↥(growingDensityPinnedWindowBetween e f),
    kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable x i.val)

noncomputable instance (W : ℕ) (q ε : ℝ) (e f : Fin n) :
    DecidablePred (probeBufferEvent W q ε e f) := fun _ ↦ Classical.propDecidable _

theorem probeBuffer_event_bound (hW : 2≤W)
    (r : Fin (n+1)) (b : Bool) (κ : OpenPathEdgeAssignment n) (q δ D ε : ℝ)
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hD : 0≤D) (hδW : 12≤δ*(W:ℝ))
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (e f : Fin n) (hef : e.val+2 ≤ f.val) (hr : r∉growingDensityPinnedWindowBetween e f)
    (hb : 1 ≤ (W-kernelBalancedLevel W q)/3)
    (hε : 0≤ε) (hε' : ε≤2) (hεW : 2≤(W:ℝ)*ε) :
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if probeBufferEvent W q ε e f z
      then growingDensityPinnedFixedSignTableProbability W r b κ q y z else 0) ≤
        probeBufferPenalty W D ε (growingDensityPinnedWindowBetween e f).card := by
  classical
  have h := probeBuffer_allBad_event hW r b κ q δ D ε hq hδ hq' hD hδW y hy
    (growingDensityPinnedWindowBetween e f) (probeBufferCuts W e f)
    (fun x hx hCut hp ↦ probeBuffer_normalizer_lower hW r b κ q D hq (by linarith) hD y hy
      e f hef hr x hx hCut.1 hCut.2 hb hp) hε hε' hεW
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hB : probeBufferEvent W q ε e f z
  · rw [ite_eq_left hB,ite_eq_left (show probeBufferCuts W e f z ∧ _ from hB)]
  · rw [ite_eq_right hB]
    exact (ite_eq_right hB).symm

end NHBandPoisson

