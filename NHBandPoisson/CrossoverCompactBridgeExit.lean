module

public import NHBandPoisson.CrossoverCompactBridgeWindowLaw
public import NHBandPoisson.GinibreSpectralBridgeExit

/-! At positive total times the spectral compact bridge stays in a
fixed small-step chart with probability approaching one. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_crossoverCompactBridge_step_bound (k : ℕ)
    {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) :
    ∃ C>0,∀ (τ : ℝ), 0<τ → τ≤TMin/2 → ∀ l : ℕ, 1≤l →
      TMin≤(l+1:ℝ)*τ → (l+1:ℝ)*τ≤TMax →
      ∀ i : Fin (l+1),
        (ginibreSpectralHeatBridge k τ l).map (Function.eval i)≤
          ENNReal.ofReal C • H[k].withDensity (ginibreSpectralHeatKernel k τ) := by
  obtain ⟨C,hC,H⟩ := exists_crossoverCompactBridgeMarginalDensity_le k
    (half_pos hMin) (by linarith : TMin/2≤TMax)
  refine ⟨C,hC,?_⟩
  intro τ hτ hSmall l hl hL hU i
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hl
  subst l
  have hTime : τ+(n+1:ℝ)*τ=(((1+n:ℕ)+1:ℝ))*τ := by push_cast; ring
  have hR : TMin/2≤(n+1:ℝ)*τ := by
    have hL' := hL.trans_eq hTime.symm
    linarith only [hL',hSmall]
  let e := ginibreCyclicWindowIndex (show 0+1≤0+1+n+1 by omega) i
  let V (x : Fin (1+n+1)→G[k]) := ginibreOrderedFinProduct (x ∘ e)
  have hV : Function.eval i=V := by
    funext x
    unfold V
    rw [ginibreOrderedFinProduct_succ,ginibreOrderedFinProduct_zero,mul_one]
    change x i=x (finCycle i (Fin.castLE _ (0:Fin 1)))
    rw [finCycle_apply]
    have hZero : Fin.castLE (show 1≤1+n+1 by omega) (0:Fin 1)=(0:Fin (1+n+1)) := Fin.ext rfl
    rw [hZero,zero_add]
  have hLaw : (ginibreSpectralHeatBridge k τ (1+n)).map V=
      H[k].withDensity (crossoverCompactBridgeMarginalDensity k τ ((n+1:ℝ)*τ)) := by
    simpa only [Nat.cast_zero,zero_add,one_mul] using
      map_crossover_compactBridge_cyclicWindowProduct k 0 n hτ i
  rw [hV,hLaw,← withDensity_smul (ENNReal.ofReal C) (measurable_ginibreSpectralHeatKernel k τ)]
  exact withDensity_mono (ae_of_all _ fun u ↦ H hτ hR (hTime.trans_le hU) u)

theorem exists_crossoverCompactBridge_exit_le (k : ℕ)
    {TMin TMax ε : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) (hε : 0<ε) :
    ∃ δ C b : ℝ,0<δ ∧ 0<C ∧ 0<b ∧ ∀ {τ : ℝ},0<τ → τ≤δ → ∀ l : ℕ,1≤l →
      TMin≤(l+1:ℝ)*τ → (l+1:ℝ)*τ≤TMax →
      ginibreSpectralHeatBridge k τ l {x | ∃ i, ε≤ginibreAngularStepEnergy (x i)}≤
        ENNReal.ofReal (C*(l+1:ℝ)*Real.exp (-b/τ)) := by
  obtain ⟨D,hD,HD⟩ := exists_crossoverCompactBridge_step_bound k hMin hMax
  obtain ⟨δ,C,b,hδ,hC,hb,HE⟩ := exists_ginibreSpectralHeatStep_exit_bound k ε hε
  refine ⟨min (TMin/2) δ,D*C,b,lt_min (half_pos hMin) hδ,mul_pos hD hC,hb,?_⟩
  intro τ hτ hSmall l hl hL hU
  let ν := ginibreSpectralHeatBridge k τ l
  let η := H[k].withDensity (ginibreSpectralHeatKernel k τ)
  let A : Set G[k] := {u | ginibreAngularStepEnergy u<ε}
  have hA : MeasurableSet A := measurableSet_lt measurable_ginibreAngularStepEnergy measurable_const
  have h := measure_ginibreBridge_any_exit_le ν η (HD τ hτ
    (hSmall.trans (min_le_left _ _)) l hl hL hU) hA
  have hE : η Aᶜ≤ENNReal.ofReal (C*Real.exp (-b/τ)) := by
    have he : Aᶜ={u : G[k] | ε≤ginibreAngularStepEnergy u} := by
      ext u
      change (¬ ginibreAngularStepEnergy u<ε) ↔ ε≤ginibreAngularStepEnergy u
      exact not_lt
    rw [he]
    exact HE τ hτ (hSmall.trans (min_le_right _ _))
  have hSet : {x : Fin (l+1)→G[k] | ∃ i,ε≤ginibreAngularStepEnergy (x i)}=
      {x | ∃ i,x i∉A} := by ext x; simp [A,not_lt]
  rw [hSet]
  calc
    _ ≤ (Fintype.card (Fin (l+1)):ℝ≥0∞)*ENNReal.ofReal D*η Aᶜ := h
    _ ≤ (Fintype.card (Fin (l+1)):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (C*Real.exp (-b/τ)) :=
      mul_le_mul' le_rfl hE
    _ = _ := by
      rw [Fintype.card_fin,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0≤((l+1:ℕ):ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0≤((l+1:ℕ):ℝ)*D)]
      congr 1
      push_cast
      ring

theorem tendsto_crossoverCompactBridge_exit_zero (k : ℕ) {TMin TMax ε : ℝ}
    (hMin : 0<TMin) (hMax : TMin≤TMax) (hε : 0<ε)
    (l : ℕ→ℕ) (τ : ℕ→ℝ)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hCrit : ∀ᶠ n in atTop,0<τ n ∧ 1≤l n ∧ TMin≤(l n+1:ℝ)*τ n ∧ (l n+1:ℝ)*τ n≤TMax) :
    Tendsto (fun n ↦ ginibreSpectralHeatBridge k (τ n) (l n)
      {x | ∃ i,ε≤ginibreAngularStepEnergy (x i)}) atTop (𝓝 0) := by
  obtain ⟨δ,C,b,hδ,hC,hb,H⟩ := exists_crossoverCompactBridge_exit_le k hMin hMax hε
  have hδ' : ∀ᶠ n in atTop,τ n≤δ := (hτ.eventually (gt_mem_nhds hδ)).mono fun _ h ↦ h.le
  have hUpper : Tendsto (fun n ↦ ENNReal.ofReal ((2*C*TMax/b^2)*τ n)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hτ.const_mul (2*C*TMax/b^2))
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hCrit,hδ'] with n hn hτδ
  obtain ⟨hτ₀,hl,hL,hU⟩ := hn
  refine (H hτ₀ hτδ _ hl hL hU).trans (ENNReal.ofReal_le_ofReal ?_)
  have hT₀ : 0≤TMax := hMin.le.trans hMax
  have hx : 0<b/τ n := div_pos hb hτ₀
  have hExp : Real.exp (-b/τ n)≤2*(τ n)^2/b^2 := by
    have he := Real.pow_div_factorial_le_exp (b/τ n) hx.le 2
    norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, mul_one] at he
    have hInv := one_div_le_one_div_of_le (show 0<(b/τ n)^2/2 by positivity) he
    rw [neg_div,Real.exp_neg,← one_div]
    refine hInv.trans_eq ?_
    field_simp
  calc
    _ ≤ C*(l n+1:ℝ)*(2*(τ n)^2/b^2) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = (2*C/b^2)*τ n*((l n+1:ℝ)*τ n) := by ring
    _ ≤ (2*C/b^2)*τ n*TMax := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by ring

end NHBandPoisson
