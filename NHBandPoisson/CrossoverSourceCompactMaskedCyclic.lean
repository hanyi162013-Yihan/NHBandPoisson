module

public import NHBandPoisson.CrossoverCompactBridgeCyclicScores
public import NHBandPoisson.CrossoverSourceCompactMaskedArc

/-! Deterministic subsets of the compact ring inherit its centered
finite-range second-moment bound, uniformly in the subset. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

private theorem crossoverCyclicBlockIndex_eq {L m N : ℕ} [NeZero L]
    (hW : N+m≤L) (hN : N+1≤L) (start : Fin L) (i : Fin m) :
    let j := Fin.natAdd N i
    let hj : N ≤ j.val := Nat.le_add_right N i.val
    ginibreCyclicWindowIndex hW start ∘ crossoverBackwardBlockIndex j hj =
      ginibreCyclicWindowIndex hN (ginibreCyclicWindowIndex (by omega : m≤L) start i) := by
  intro j hj
  funext a
  let e := crossoverBackwardBlockIndex j hj
  have hval : (e a).val=i.val+a.val := by
    change N+i.val-N+a.val=i.val+a.val
    omega
  have he : Fin.castLE hW (e a)=Fin.castLE hN a+Fin.castLE (by omega : m≤L) i := by
    apply Fin.ext
    have hLt : a.val+i.val<L := by have ha := a.isLt; have hi := i.isLt; omega
    simp only [Fin.val_castLE,Fin.val_add,Nat.mod_eq_of_lt hLt,hval]
    omega
  change Fin.castLE hW (e a)+start=Fin.castLE hN a+(Fin.castLE (by omega : m≤L) i+start)
  rw [he,add_assoc]

private def paddedMask {L m N : ℕ} [NeZero L] (hm : m ≤ L) (start : Fin L)
    (A : Fin L → Bool) (i : Fin (N + m)) : Bool :=
  if hi : N ≤ i.val then
    A (ginibreCyclicWindowIndex hm start ⟨i.val - N, by have := i.isLt; omega⟩)
  else false

private theorem sum_maskedCyclicBlockScore_eq_arc {X : Type*} {L m N : ℕ} [NeZero L]
    (hm : m ≤ L) (hW : N + m ≤ L) (hN : N + 1 ≤ L) (start : Fin L)
    (A : Fin L → Bool) (F : (Fin (N + 1) → X) → ℝ) (x : Fin L → X) (c : ℝ) :
    (∑ i : Fin (N + m), if hi : N ≤ i.val ∧ paddedMask hm start A i = true then
      F (x ∘ ginibreCyclicWindowIndex hW start ∘ crossoverBackwardBlockIndex i hi.1) - c else 0) =
    ∑ i : Fin m, (if A (ginibreCyclicWindowIndex hm start i) = true then
      crossoverCyclicBlockScore hN F x (ginibreCyclicWindowIndex hm start i) - c else 0) := by
  rw [Fin.sum_univ_add]
  have hZero : (∑ i : Fin N, if hi : N ≤ (Fin.castAdd m i).val ∧
      paddedMask hm start A (Fin.castAdd m i) = true then
      F (x ∘ ginibreCyclicWindowIndex hW start ∘ crossoverBackwardBlockIndex (Fin.castAdd m i) hi.1)
        - c else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact dite_eq_right (fun hi ↦ (not_le_of_gt i.isLt) hi.1)
  rw [hZero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have hi : N ≤ (Fin.natAdd N i).val := by simp
  have hMask : paddedMask hm start A (Fin.natAdd N i) = A (ginibreCyclicWindowIndex hm start i) := by
    rw [paddedMask, dite_eq_left hi]
    congr 2
    apply Fin.ext
    simp
  by_cases hA : A (ginibreCyclicWindowIndex hm start i) = true
  · rw [ite_eq_left hA, dite_eq_left ⟨hi, hMask.trans hA⟩]
    unfold crossoverCyclicBlockScore
    have h := crossoverCyclicBlockIndex_eq hW hN start i
    dsimp only at h
    rw [h]
  · rw [ite_eq_right hA, dite_eq_right fun hh ↦ hA (hMask.symm.trans hh.2)]

set_option maxHeartbeats 8000000 in
theorem exists_memLp_and_integral_sq_crossoverSourceCompactMaskedCyclic_le
    (k : ℕ) {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) :
    ∃ D>0,∀ {t : ℝ},0<t → ∀ (l N : ℕ) (hLarge : 6*N+3≤l+1),
      TMin≤(l+1:ℝ)*t → (l+1:ℝ)*t≤TMax →
      ∀ (A : Fin (l+1) → Bool) (F : (Fin (N+1)→G[k])→ℝ),Measurable F →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let P := Measure.pi (fun _ : Fin (N+1) ↦ η)
      let ν := ginibreSpectralHeatBridge k t l
      let Y (x : Fin (l+1)→G[k]) := ∑ i, if A i = true then
        crossoverCyclicBlockScore (by omega : N+1≤l+1) F x i-(∫ z,F z ∂P) else 0
      MemLp F 2 P → MemLp Y 2 ν ∧ (∫ x,(Y x)^2 ∂ν)≤D*(l+1:ℝ)*((2:ℝ)^N*variance F P) := by
  obtain ⟨D,hD,hArc⟩ := exists_memLp_and_integral_sq_crossoverSourceCompactMaskedArc_le k hMin hMax
  refine ⟨16*D,by positivity,?_⟩
  intro t ht l N hLarge hLo hHi A F hF η P ν Y hLp
  let m := (l+1)/2
  let n := l+1-m
  let s : Fin (l+1) := ⟨m,by dsimp only [m]; omega⟩
  let c := ∫ z,F z ∂P
  have hm : N+m≤l := by dsimp only [m]; omega
  have hn : N+n≤l := by dsimp only [n,m]; omega
  have hm' : l+1≤3*(l+1-(N+m)) := by dsimp only [m]; omega
  have hn' : l+1≤3*(l+1-(N+n)) := by dsimp only [n,m]; omega
  let u := ginibreCyclicWindowIndex (hm.trans (Nat.le_succ _)) (0:Fin (l+1))
  let v := ginibreCyclicWindowIndex (hn.trans (Nat.le_succ _)) s
  let a := paddedMask (by omega : m ≤ l+1) (0 : Fin (l+1)) A (N := N)
  let b := paddedMask (by omega : n ≤ l+1) s A (N := N)
  let U (x : Fin (l+1)→G[k]) := ∑ i : Fin (N+m),if hi : N ≤ i.val ∧ a i = true then
    F (x ∘ u ∘ crossoverBackwardBlockIndex i hi.1)-c else 0
  let V (x : Fin (l+1)→G[k]) := ∑ i : Fin (N+n),if hi : N ≤ i.val ∧ b i = true then
    F (x ∘ v ∘ crossoverBackwardBlockIndex i hi.1)-c else 0
  let B := (2:ℝ)^N*variance F P
  have hB : 0≤B := mul_nonneg (pow_nonneg (by norm_num) _) (variance_nonneg _ _)
  have hU : MemLp U 2 ν ∧ (∫ x,(U x)^2 ∂ν)≤D*((N+m:ℕ):ℝ)*B*4 := by
    have h := hArc ht l (N+m) N hm hm' hLo hHi 0 a F hF hLp
    exact ⟨h.1,h.2.trans_eq (by dsimp only [B]; ring)⟩
  have hV : MemLp V 2 ν ∧ (∫ x,(V x)^2 ∂ν)≤D*((N+n:ℕ):ℝ)*B*4 := by
    have h := hArc ht l (N+n) N hn hn' hLo hHi s b F hF hLp
    exact ⟨h.1,h.2.trans_eq (by dsimp only [B]; ring)⟩
  have hN : N+1≤l+1 := by omega
  have hY : Y=U+V := by
    funext x
    let g (i : Fin (l+1)) := if A i = true then crossoverCyclicBlockScore hN F x i-c else 0
    change (∑ i, g i)=U x+V x
    rw [show U x=∑ i : Fin m, g (ginibreCyclicWindowIndex (by omega) 0 i) from
      sum_maskedCyclicBlockScore_eq_arc (by omega) (hm.trans (Nat.le_succ _)) hN 0 A F x c]
    rw [show V x=∑ i : Fin n, g (ginibreCyclicWindowIndex (by omega) s i) from
      sum_maskedCyclicBlockScore_eq_arc (by omega) (hn.trans (Nat.le_succ _)) hN s A F x c]
    exact sum_eq_cyclicWindow_halves (by omega : 1≤l) g
  have hYP : MemLp Y 2 ν := hY ▸ hU.1.add hV.1
  have hY₂ := (memLp_two_iff_integrable_sq hYP.aestronglyMeasurable).mp hYP
  have hU₂ := (memLp_two_iff_integrable_sq hU.1.aestronglyMeasurable).mp hU.1
  have hV₂ := (memLp_two_iff_integrable_sq hV.1.aestronglyMeasurable).mp hV.1
  refine ⟨hYP,?_⟩
  calc
    _ ≤ ∫ x,2*((U x)^2+(V x)^2) ∂ν := by
      apply integral_mono hY₂ ((hU₂.add hV₂).const_mul _)
      intro x
      change (Y x)^2≤2*((U x)^2+(V x)^2)
      rw [hY]
      change (U x+V x)^2≤2*((U x)^2+(V x)^2)
      nlinarith only [sq_nonneg (U x-V x)]
    _ = 2*((∫ x,(U x)^2 ∂ν)+(∫ x,(V x)^2 ∂ν)) := by rw [integral_const_mul,integral_add hU₂ hV₂]
    _ ≤ 2*(D*((N+m:ℕ):ℝ)*B*4+D*((N+n:ℕ):ℝ)*B*4) := by gcongr; exacts [hU.2,hV.2]
    _ = (8*D*B)*(((N+m:ℕ):ℝ)+((N+n:ℕ):ℝ)) := by ring
    _ ≤ (8*D*B)*(2*(l+1:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (show N+m+(N+n)≤2*(l+1) by dsimp only [n,m]; omega)
    _ = _ := by dsimp only [B]; ring

end NHBandPoisson
