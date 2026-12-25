module

public import NHBandPoisson.CrossoverCompactBridgeBlockScores

/-! Removing deterministic terms from a compact bridge subarc preserves
the uniform finite-range second-moment bound. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

private def maskedScore {X : Type*} {m N : ℕ} (F : (Fin (N+1)→X)→ℝ)
    (A : Fin m → Bool) (i : Fin m) (x : Fin m→X) : ℝ :=
  if hi : N ≤ i.val ∧ A i = true then F (x ∘ crossoverBackwardBlockIndex i hi.1) else 0

theorem exists_memLp_and_integral_sq_crossoverSourceCompactMaskedArc_le
    (k : ℕ) {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) :
    ∃ D>0,∀ {t : ℝ},0<t → ∀ (l m N : ℕ) (hm : m≤l),
      l+1≤3*(l+1-m) → TMin≤(l+1:ℝ)*t → (l+1:ℝ)*t≤TMax →
      ∀ (start : Fin (l+1)) (A : Fin m → Bool) (F : (Fin (N+1)→G[k])→ℝ),Measurable F →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let P := Measure.pi (fun _ : Fin (N+1) ↦ η)
      let ν := ginibreSpectralHeatBridge k t l
      let e := ginibreCyclicWindowIndex (hm.trans (Nat.le_succ _)) start
      let Y (x : Fin (l+1)→G[k]) := ∑ i : Fin m, if hi : N ≤ i.val ∧ A i = true then
        F (x ∘ e ∘ crossoverBackwardBlockIndex i hi.1)-(∫ z,F z ∂P) else 0
      MemLp F 2 P → MemLp Y 2 ν ∧ (∫ x,(Y x)^2 ∂ν)≤D*((m:ℝ)*((2:ℝ)^N*variance F P)*4) := by
  obtain ⟨D,hD,hSum⟩ := exists_memLp_and_integral_sq_crossoverCompactBridgeLocalSum_le k hMin hMax
  refine ⟨D,hD,?_⟩
  intro t ht l m N hm hm' hLo hHi start A F hF η P ν e Y hLp
  let Pm := Measure.pi (fun _ : Fin m ↦ η)
  let f := maskedScore F A
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  have hfMeas (i : Fin m) : Measurable (f i) := by
    unfold f maskedScore
    split_ifs
    · exact hF.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    · exact measurable_const
  have hRead (i : Fin m) (x y : Fin m → G[k])
      (h : ∀ j : Fin m, i.val - N ≤ j.val → j.val ≤ i.val → x j = y j) : f i x = f i y := by
    unfold f maskedScore
    split_ifs
    · apply congrArg F
      funext j
      apply h
      · exact Nat.le_add_right _ _
      · change i.val - N + j.val ≤ i.val
        have hj := j.isLt
        omega
    · rfl
  have hSlice (i : Fin m) (hi : N ≤ i.val) : MeasurePreserving
      (fun x : Fin m→G[k] ↦ x ∘ crossoverBackwardBlockIndex i hi) Pm P :=
    measurePreserving_pi_restrict_embedding (crossoverBackwardBlockIndex i hi) η
  have hActive (i : Fin m) (hi : N ≤ i.val ∧ A i = true) : f i=F ∘ (fun x ↦ x ∘ crossoverBackwardBlockIndex i hi.1) := by
    funext x
    simp only [f,maskedScore,dite_eq_left hi,Function.comp_apply]
  have hInactive (i : Fin m) (hi : ¬ (N ≤ i.val ∧ A i = true)) : f i=0 := by
    funext x
    simp only [f,maskedScore,dite_eq_right hi,Pi.zero_apply]
  have hfLp (i : Fin m) : MemLp (f i) 2 Pm := by
    by_cases hi : N ≤ i.val ∧ A i = true
    · rw [hActive i hi]
      exact hLp.comp_measurePreserving (hSlice i hi.1)
    · rw [hInactive i hi]
      exact memLp_const (μ:=Pm) (p:=2) (0:ℝ)
  have hMean (i : Fin m) (hi : N ≤ i.val ∧ A i = true) : (∫ x,f i x ∂Pm)=(∫ z,F z ∂P) := by
    simp only [f,maskedScore,dite_eq_left hi]
    rw [← (hSlice i hi.1).map_eq,integral_map (hSlice i hi.1).aemeasurable hF.aestronglyMeasurable]
  have hVar₀ : 0≤variance F P := variance_nonneg _ _
  have hVar (i : Fin m) : variance (f i) Pm≤variance F P := by
    by_cases hi : N ≤ i.val ∧ A i = true
    · rw [hActive i hi]
      exact le_of_eq ((hSlice i hi.1).variance_fun_comp hF.aemeasurable)
    · rw [hInactive i hi,variance_zero]
      exact hVar₀
  let Z (x : Fin (l+1)→G[k]) := ∑ i : Fin m,(f i (x ∘ e)-∫ u,f i u ∂Pm)
  have hZ : MemLp Z 2 ν ∧ (∫ x,(Z x)^2 ∂ν)≤D*((m:ℝ)*((2:ℝ)^N*variance F P)*4) :=
    hSum ht l m hm hm' hLo hHi start N f hfMeas hRead hfLp hVar₀ hVar
  have hEq : Y=Z := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : N ≤ i.val ∧ A i = true
    · rw [dite_eq_left hi,hMean i hi]
      simp only [f,maskedScore,dite_eq_left hi,Function.comp_assoc]
    · simp only [dite_eq_right hi,f,maskedScore,integral_zero,sub_zero]
  rwa [hEq]

end NHBandPoisson
