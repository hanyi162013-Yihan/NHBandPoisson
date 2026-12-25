module

public import NHBandPoisson.CrossoverArcPhysicalSpatialMultiplierLimit

/-! The spatial multiplier estimate is uniform over every winding and every
pair of pinned arrays with sufficiently small increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace NHBandPoisson

def crossoverArcGaugedSpatialMultiplier {l : ℕ} (k : ℕ) (A : Finset (Fin (l+1)))
    (a : Fin (l+1)→ℂ) (ε w : ℂ) (b y : Fin (l+1)→ℝ) : ℂ :=
  let β i := ε*a i
  let g (i : Fin (l+1)) : ℂ := if i∈A then 1 else 0
  let p := crossoverArcSpatialBlockPinAction (k+1) β (crossoverArcPhysicalMassShares b)
  let G := 2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re
  crossoverArcPhysicalSpatialMultiplier k β g (ε*w) (p+G) b y

theorem exists_eventually_norm_crossoverArcGaugedSpatialMultiplier_sub_le
    (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop) (T : ℝ)
    (A : ∀ n,Finset (Fin (l n+1))) (a : ∀ n,Fin (l n+1)→ℂ) (ε : ℕ→ℂ) (w : ℂ)
    {B d : ℝ} (hd : Tendsto (fun j ↦ ((A j).card:ℝ)/(l j+1:ℝ)) atTop (𝓝 d))
    (hInputs : ∀ᶠ n in atTop, 3≤l n+1 ∧ (l n+1:ℝ)≤T*(k n+1:ℝ) ∧
      (k n+1:ℝ)*(l n+1:ℝ)*‖ε n‖^2=1 ∧ ∀ i,‖a n i‖≤B)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ ρ>0, ∀ᶠ n in atTop, ∀ b y : Fin (l n+1)→ℝ,
      (∑ i,b i)=0 → (∀ i,|b i|≤ρ ∧ |y i|≤ρ) →
      ‖crossoverArcGaugedSpatialMultiplier (k n) (A n) (a n) (ε n) w b y-Complex.exp ((d*‖w‖^2:ℝ):ℂ)‖≤δ := by
  by_contra h
  let ρ (j : ℕ) := 1/(j+1:ℝ)
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hBad (j : ℕ) : ∃ n≥j, ∃ b y : Fin (l n+1)→ℝ, (∑ i,b i)=0 ∧
      (∀ i,|b i|≤ρ j ∧ |y i|≤ρ j) ∧
      δ<‖crossoverArcGaugedSpatialMultiplier (k n) (A n) (a n) (ε n) w b y-Complex.exp ((d*‖w‖^2:ℝ):ℂ)‖ := by
    have hpos : 0<ρ j := by unfold ρ; positivity
    have hn := fun H ↦ h (Exists.intro (ρ j) (And.intro hpos H))
    obtain ⟨n,hnj,hfail⟩ := frequently_atTop.mp (not_eventually.mp hn) j
    push Not at hfail
    exact ⟨n,hnj,hfail⟩
  choose n hn b y hb hstep hfail using hBad
  have hNt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hGood := hNt.eventually hInputs
  have hM := tendsto_crossoverArcPhysicalSpatialMultiplier (l ∘ n) (k ∘ n) (hk.comp hNt) T
    (fun j ↦ A (n j)) (fun j ↦ a (n j)) (ε ∘ n) w b y hρ (hd.comp hNt) (B:=B)
    (hGood.mono fun j hj ↦ ⟨hj.1,hj.2.1,hj.2.2.1,hb j,fun i ↦
      ⟨(hstep j i).1,(hstep j i).2,hj.2.2.2 i⟩⟩)
  have h := Metric.tendsto_nhds.mp hM δ hδ
  obtain ⟨j,hj⟩ := h.exists
  exact (not_lt_of_ge (hfail j).le) (by simpa only [dist_eq_norm,Function.comp_apply,crossoverArcGaugedSpatialMultiplier] using hj)

end NHBandPoisson
