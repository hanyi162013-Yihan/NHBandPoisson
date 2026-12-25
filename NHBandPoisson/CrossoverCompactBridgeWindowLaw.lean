module

public import NHBandPoisson.CrossoverCompactBridgePositiveTimeMoments
public import NHBandPoisson.GinibreSpectralBridgeIntervalMoments

/-! Cyclic windows at any starting site have the same compact bridge
marginal law. This gives positive-time estimates for short increments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 5500000 in
theorem map_crossover_compactBridge_cyclicWindowProduct (k m n : ℕ) {τ : ℝ} (hτ : 0<τ)
    (start : Fin (m+1+n+1)) :
    let e := ginibreCyclicWindowIndex (show m+1≤m+1+n+1 by omega) start
    let V (x : Fin (m+1+n+1)→G[k]) := ginibreOrderedFinProduct (x ∘ e)
    (ginibreSpectralHeatBridge k τ (m+1+n)).map V=
      H[k].withDensity (crossoverCompactBridgeMarginalDensity k ((m+1:ℝ)*τ) ((n+1:ℝ)*τ)) := by
  intro e V
  let P (x : Fin (m+1+n+1)→G[k]) := ginibreOrderedFinProduct
    (fun i : Fin (m+1) ↦ x (Fin.castSucc (Fin.castAdd n i)))
  let R (x : Fin (m+1+n+1)→G[k]) := x ∘ finCycle start
  have hV : V=P ∘ R := by
    funext x
    unfold V P R Function.comp e ginibreCyclicWindowIndex
    congr 1
  let : Measure.IsInvInvariant H[k] := ⟨(measurePreserving_inv_complexUnitaryHaar (I:=Fin k)).map_eq⟩
  have hR := measurePreserving_ginibreNormalizedClosedBridge_windowRotate H[k]
    (ginibreSpectralHeatKernel k) (measurable_ginibreSpectralHeatKernel k τ) (m+1+n) start
  have hP : Measurable P := (measurable_ginibreOrderedFinProduct _).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc (Fin.castAdd n i)))
  rw [hV,← Measure.map_map hP hR.measurable]
  change ((ginibreSpectralHeatBridge k τ (m+1+n)).map R).map P=_
  rw [show (ginibreSpectralHeatBridge k τ (m+1+n)).map R=
    ginibreSpectralHeatBridge k τ (m+1+n) from hR.map_eq]
  exact map_crossover_compactBridge_prefixProduct k m n hτ

set_option maxHeartbeats 6200000 in
theorem exists_lintegral_crossover_compactBridge_interval_energy_le (k : ℕ) (hk : 0<k)
    {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) (j : ℕ) (hj : 0<j) :
    ∃ C>0,∀ {l : ℕ} {τ : ℝ}, 0<τ → TMin≤(l+1:ℝ)*τ → (l+1:ℝ)*τ≤TMax →
      ∀ a b : ℕ, a≤b → b≤l+1 → ((b-a:ℕ):ℝ)*τ≤TMin/2 →
      (∫⁻ x : Fin (l+1)→G[k],ENNReal.ofReal
        ((ginibreAngularStepEnergy (ginibreGroupIntervalProduct x a b))^j)
        ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*(((b-a:ℕ):ℝ)*τ)^j) := by
  obtain ⟨C,hC,H⟩ := exists_lintegral_crossoverCompactBridgeMarginal_energy_pow_le k hk
    (half_pos hMin) (by linarith : TMin/2≤TMax) j
  refine ⟨C,hC,?_⟩
  intro l τ hτ hLow hHigh a b hab hb hLen
  let m := b-a
  have hM : m≤l+1 := (Nat.sub_le b a).trans hb
  by_cases hm : m=0
  · have he (x : Fin (l+1)→G[k]) : ginibreGroupIntervalProduct x a b=1 := by
      unfold ginibreGroupIntervalProduct
      rw [dite_eq_left hb]
      rw [← ginibreOrderedFinProduct_cast hm.symm (ginibreIntervalSlice x a b hb)]
      exact ginibreOrderedFinProduct_zero _
    have hE : ginibreAngularStepEnergy (1:G[k])=0 := by
      simp [ginibreAngularStepEnergy,ginibreHilbertSchmidtSq_eq_sum]
    simp_rw [he,hE,zero_pow hj.ne',ENNReal.ofReal_zero,lintegral_zero]
    exact zero_le
  have hProper : m≤l := by
    by_contra hn
    have he : m=l+1 := by omega
    have ht : ((m:ℕ):ℝ)*τ=(l+1:ℝ)*τ := by rw [he,Nat.cast_succ]
    change ((m:ℕ):ℝ)*τ≤TMin/2 at hLen
    linarith
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hProper
  obtain ⟨m₀,hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hSize : l=m₀+1+n := by omega
  have hLength : b-a=m₀+1 := hm₀
  clear hn
  subst l
  let start : Fin (m₀+1+n+1) := ⟨a,by omega⟩
  let V (x : Fin (m₀+1+n+1)→G[k]) := ginibreOrderedFinProduct
    (x ∘ ginibreCyclicWindowIndex (show m₀+1≤m₀+1+n+1 by omega) start)
  let F (u : G[k]) := ENNReal.ofReal ((ginibreAngularStepEnergy u)^j)
  have hF : Measurable F := (measurable_ginibreAngularStepEnergy.pow_const _).ennreal_ofReal
  have hV : Measurable V := (measurable_ginibreOrderedFinProduct _).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
  have hEq (x : Fin (m₀+1+n+1)→G[k]) :
      ginibreGroupIntervalProduct x a b=V x := by
    unfold ginibreGroupIntervalProduct V
    rw [dite_eq_left hb,← ginibreOrderedFinProduct_cast hLength.symm]
    congr 1
    funext i
    apply congrArg x
    apply Fin.ext
    unfold ginibreCyclicWindowIndex ginibreIntervalSite
    rw [finCycle_apply,Fin.val_add]
    change a+i.val=(i.val+a)%(m₀+1+n+1)
    rw [Nat.add_comm i.val a,Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  let ω := ginibreSpectralHeatBridge k τ (m₀+1+n)
  have hLaw : ω.map V=H[k].withDensity
      (crossoverCompactBridgeMarginalDensity k ((m₀+1:ℝ)*τ) ((n+1:ℝ)*τ)) :=
    map_crossover_compactBridge_cyclicWindowProduct k m₀ n hτ start
  have hTime : (m₀+1:ℝ)*τ+(n+1:ℝ)*τ=(((m₀+1+n:ℕ)+1:ℝ))*τ := by push_cast; ring
  have hRest : TMin/2≤(n+1:ℝ)*τ := by
    rw [hLength,Nat.cast_succ] at hLen
    linarith
  change (∫⁻ x,F (ginibreGroupIntervalProduct x a b) ∂ω)≤_
  calc
    _ = ∫⁻ x,F (V x) ∂ω := lintegral_congr fun x ↦ congrArg F (hEq x)
    _ = ∫⁻ u,F u ∂ω.map V := (lintegral_map hF hV).symm
    _ ≤ _ := by
      rw [hLaw,hLength,Nat.cast_succ]
      exact H (by positivity) hRest (hTime.trans_le hHigh)

end NHBandPoisson
