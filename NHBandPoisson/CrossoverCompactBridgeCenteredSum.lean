module

public import NHBandPoisson.CrossoverCompactBridgeWindowCenteredSum

/-! Splitting the ring into two proper windows bounds the variance of
a sum centered at the one-step mean under the free heat law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 11000000 in
theorem sum_eq_cyclicWindow_halves {A : Type*} [AddCommMonoid A]
    {n : ℕ} (hn : 1≤n) (f : Fin (n+1)→A) :
    let m := (n+1)/2
    let l := n+1-m
    let e := ginibreCyclicWindowIndex (show m≤n+1 by omega) (0:Fin (n+1))
    let j := ginibreCyclicWindowIndex (show l≤n+1 by omega) ⟨m,by omega⟩
    (∑ i,f i)=(∑ i,f (e i))+(∑ i,f (j i)) := by
  intro m l e j
  have hml : m+l=n+1 := by dsimp only [l,m]; omega
  let y (i : Fin (m+l)) := f (Fin.cast hml i)
  calc
    _ = ∑ i : Fin (m+l),y i := (Fintype.sum_equiv (finCongr hml) y f (fun _ ↦ rfl)).symm
    _ = _ := by
      rw [Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        change f (Fin.cast hml (Fin.castAdd l i))=f (e i)
        apply congrArg f
        apply Fin.ext
        simp [e,ginibreCyclicWindowIndex,finCycle_apply]
      · apply Finset.sum_congr rfl
        intro i _
        change f (Fin.cast hml (Fin.natAdd m i))=f (j i)
        apply congrArg f
        have hLt : m+i.val<n+1 := by have hi := i.isLt; omega
        apply Fin.ext
        simp only [Fin.val_cast,Fin.val_natAdd,j,ginibreCyclicWindowIndex,finCycle_apply,Fin.val_add,Fin.val_castLE]
        rw [Nat.add_comm i.val m,Nat.mod_eq_of_lt hLt]

set_option maxHeartbeats 17000000 in
theorem exists_memLp_and_integral_sq_crossoverCompactBridgeCenteredSum_le
    (k : ℕ) {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) :
    ∃ D>0,∀ {t : ℝ},0<t → ∀ l : ℕ,1≤l → TMin≤(l+1:ℝ)*t → (l+1:ℝ)*t≤TMax →
      ∀ f : G[k]→ℝ,Measurable f →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let ν := ginibreSpectralHeatBridge k t l
      let Y (x : Fin (l+1)→G[k]) := ∑ i,f (x i)
      MemLp f 2 η → (∫ x,f x ∂η)=0 →
      MemLp Y 2 ν ∧ (∫ x,(Y x)^2 ∂ν)≤D*(l+1:ℝ)*(∫ x,(f x)^2 ∂η) := by
  obtain ⟨D,hD,hWin⟩ := exists_memLp_and_integral_sq_crossoverCompactBridgeCenteredWindow_le k hMin hMax
  refine ⟨2*D,by positivity,?_⟩
  intro t ht l hl hl₁ hl₂ f hf η ν Y hLp hMean
  let m := (l+1)/2
  let n := l+1-m
  have hm : m≤l := by dsimp only [m]; omega
  have hn : n≤l := by dsimp only [n,m]; omega
  have hm' : l+1≤3*(l+1-m) := by dsimp only [m]; omega
  have hn' : l+1≤3*(l+1-n) := by dsimp only [n,m]; omega
  let s : Fin (l+1) := ⟨m,by omega⟩
  let e := ginibreCyclicWindowIndex (hm.trans (Nat.le_succ _)) (0:Fin (l+1))
  let j := ginibreCyclicWindowIndex (hn.trans (Nat.le_succ _)) s
  let U (x : Fin (l+1)→G[k]) := ∑ i,f (x (e i))
  let V (x : Fin (l+1)→G[k]) := ∑ i,f (x (j i))
  have hU : MemLp U 2 ν ∧ (∫ x,(U x)^2 ∂ν)≤D*(m:ℝ)*(∫ x,(f x)^2 ∂η) :=
    hWin ht l m hm hm' hl₁ hl₂ 0 f hf hLp hMean
  have hV : MemLp V 2 ν ∧ (∫ x,(V x)^2 ∂ν)≤D*(n:ℝ)*(∫ x,(f x)^2 ∂η) :=
    hWin ht l n hn hn' hl₁ hl₂ s f hf hLp hMean
  have hY : Y=U+V := by
    funext x
    exact sum_eq_cyclicWindow_halves hl (fun i ↦ f (x i))
  have hYP : MemLp Y 2 ν := hY ▸ hU.1.add hV.1
  have hYU := (memLp_two_iff_integrable_sq hYP.aestronglyMeasurable).mp hYP
  have hIU := (memLp_two_iff_integrable_sq hU.1.aestronglyMeasurable).mp hU.1
  have hIV := (memLp_two_iff_integrable_sq hV.1.aestronglyMeasurable).mp hV.1
  refine ⟨hYP,?_⟩
  calc
    _ ≤ ∫ x,2*((U x)^2+(V x)^2) ∂ν := by
      apply integral_mono hYU ((hIU.add hIV).const_mul _)
      intro x
      change (Y x)^2≤2*((U x)^2+(V x)^2)
      rw [hY]
      change (U x+V x)^2≤2*((U x)^2+(V x)^2)
      nlinarith only [sq_nonneg (U x-V x)]
    _ = 2*((∫ x,(U x)^2 ∂ν)+(∫ x,(V x)^2 ∂ν)) := by
      rw [integral_const_mul,integral_add hIU hIV]
    _ ≤ 2*(D*(m:ℝ)*(∫ x,(f x)^2 ∂η)+D*(n:ℝ)*(∫ x,(f x)^2 ∂η)) :=
      mul_le_mul_of_nonneg_left (add_le_add hU.2 hV.2) (by norm_num)
    _ = _ := by
      have hml : (m:ℝ)+(n:ℝ)=(l+1:ℝ) := by exact_mod_cast (show m+n=l+1 by dsimp only [m,n]; omega)
      rw [show 2*(D*(m:ℝ)*(∫ x,(f x)^2 ∂η)+D*(n:ℝ)*(∫ x,(f x)^2 ∂η))=
        (2*D)*((m:ℝ)+(n:ℝ))*(∫ x,(f x)^2 ∂η) by ring,hml]

end NHBandPoisson
