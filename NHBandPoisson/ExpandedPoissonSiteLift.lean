module

public import NHBandPoisson.ExpandedMeanLimit

/-! Uniformity over every admissible matrix size and center follows from
the sequential statement by choosing one violating size for each
aspect ratio. The optional growth condition is used at the physical
scale. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open Asymptotics
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ}


/-- Convert a moving-bulk result to one indexed by the total site count.
Here P takes the width, the site count and the center in this order. -/
theorem expanded_poisson_site_lift (hN : Tendsto N l atTop)
    (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {G : Prop} (hg : G → Tendsto W l atTop)
    {P : ℕ → ℕ → ℂ → Prop}
    (hs : ∀ w m : ℕ → ℕ, (∀ n, 1 ≤ w n) → (∀ n, 1 ≤ m n) →
      Tendsto (fun n ↦ (w n:ℝ) / Real.sqrt ((w n*m n:ℕ):ℝ)) atTop (𝓝 0) →
      (G → Tendsto w atTop atTop) → ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∀ᶠ n in atTop, P (w n) (w n*m n) (z n)) :
    ∀ᶠ i in l, ∀ z ∈ bulk δ, P (W i) (N i) z := by
  classical
  by_contra hbad
  have hf : ∃ᶠ i in l, ¬∀ z ∈ bulk δ, P (W i) (N i) z := by
    intro hh
    exact hbad (hh.mono fun _ hi ↦ not_not.mp hi)
  have hchoose (n : ℕ) : ∃ i, (1 ≤ W i ∧ W i ∣ N i) ∧ 1 ≤ N i ∧
      (W i:ℝ) / Real.sqrt (N i:ℝ) < 1 / ((n:ℝ)+1) ∧ (G → n ≤ W i) ∧
      ∃ z ∈ bulk δ, ¬P (W i) (N i) z := by
    have hlarge : ∀ᶠ i in l, G → n ≤ W i := by
      by_cases hG : G
      · exact ((hg hG).eventually_ge_atTop n).mono fun _ hi _ ↦ hi
      · exact Eventually.of_forall fun _ hG' ↦ (hG hG').elim
    have hrat := h.tendsto_div_nhds_zero.eventually_lt_const
      (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)
    obtain ⟨i,hi,hiw,hiN,hir,hig⟩ :=
      (hf.and_eventually (hw.and ((hN.eventually_ge_atTop 1).and (hrat.and hlarge)))).exists
    push Not at hi
    exact ⟨i,hiw,hiN,hir,hig,hi⟩
  choose i hiw hiN hir hig z hz hf' using hchoose
  let w n := W (i n)
  let m n := N (i n) / w n
  have he n : w n*m n = N (i n) := Nat.mul_div_cancel' (hiw n).2
  have hm n : 1 ≤ m n :=
    Nat.div_pos (Nat.le_of_dvd (hiN n) (hiw n).2) (hiw n).1
  have hr : Tendsto (fun n ↦ (w n:ℝ) / Real.sqrt ((w n*m n:ℕ):ℝ)) atTop (𝓝 0) := by
    simp_rw [he]
    exact squeeze_zero (fun _ ↦ by positivity) (fun n ↦ (hir n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hg' (hG : G) : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun n ↦ hig n hG) tendsto_id
  obtain ⟨n,hn⟩ := (hs w m (fun n ↦ (hiw n).1) hm hr hg' z hz).exists
  rw [he] at hn
  exact hf' n hn

end NHBandPoisson

