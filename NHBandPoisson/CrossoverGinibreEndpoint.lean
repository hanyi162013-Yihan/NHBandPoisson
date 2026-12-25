module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! Passing from fixed-ratio total variation to its Ginibre endpoint
by diagonal selection of finite matrix ensembles. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total variation convergence expressed uniformly over events. -/
def WindowTotalVariationTendsto {ι : Type*} (μ : ι → Measure Ω) (l : Filter ι) (ν : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ i in l, ∀ E : Set Ω, MeasurableSet E → |(μ i).real E-ν.real E|<ε

theorem crossoverGinibre_endpoint_of_windowLimits
    (X : ℕ → ℕ → Measure Ω) (Y : ℝ → Measure Ω) (ν : Measure Ω)
    (hCritical : ∀ s>0, ∃ L W : ℕ → ℕ,
      Tendsto L atTop atTop ∧ Tendsto W atTop atTop ∧
      Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 s) ∧
      WindowTotalVariationTendsto (fun n ↦ X (L n) (W n)) atTop (Y s))
    (hGinibre : ∀ L W : ℕ → ℕ,
      Tendsto L atTop atTop → Tendsto W atTop atTop →
      Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 0) →
      WindowTotalVariationTendsto (fun n ↦ X (L n) (W n)) atTop ν) :
    WindowTotalVariationTendsto Y (𝓝[Set.Ioi (0:ℝ)] 0) ν := by
  intro ε hε
  apply eventually_iff_seq_eventually.mpr
  intro s hs
  have hs₀ : Tendsto s atTop (𝓝 (0:ℝ)) := hs.mono_right nhdsWithin_le_nhds
  have hsPos : ∀ᶠ n in atTop, 0<s n := hs.eventually self_mem_nhdsWithin
  let b (n : ℕ) : ℝ := 1/(n+1)
  have hb : ∀ n, 0<b n := fun n ↦ by unfold b; positivity
  have hb₀ : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let e (n : ℕ) : ℝ := min (ε/2) (b n)
  have he (n : ℕ) : 0<e n := lt_min (half_pos hε) (hb n)
  let t (n : ℕ) := if 0<s n then s n else b n
  have ht (n : ℕ) : 0<t n := by
    unfold t
    split_ifs with h
    · exact h
    · exact hb n
  have hEq : t=ᶠ[atTop] s := hsPos.mono fun n hn ↦ ite_eq_left hn
  have ht₀ := hs₀.congr' hEq.symm
  have hApprox (n : ℕ) : ∃ L W : ℕ, n+1≤L ∧ n+1≤W ∧
      |(L:ℝ)/W-t n|<b n ∧
      ∀ E : Set Ω, MeasurableSet E → |(X L W).real E-(Y (t n)).real E|<e n := by
    obtain ⟨A,B,hA,hB,hRatio,hTV⟩ := hCritical (t n) (ht n)
    have hNear := Metric.tendsto_nhds.mp hRatio (b n) (hb n)
    have hAll : ∀ᶠ i in atTop, n+1≤A i ∧ n+1≤B i ∧
        |(A i:ℝ)/B i-t n|<b n ∧
        ∀ E : Set Ω, MeasurableSet E → |(X (A i) (B i)).real E-(Y (t n)).real E|<e n := by
      filter_upwards [hA.eventually (eventually_ge_atTop (n+1)),
        hB.eventually (eventually_ge_atTop (n+1)),hNear,hTV _ (he n)] with i hiA hiB hiR hiV
      exact ⟨hiA,hiB,by simpa only [Real.dist_eq] using hiR,hiV⟩
    obtain ⟨i,hi⟩ := hAll.exists
    exact ⟨A i,B i,hi⟩
  choose L W hL hW hR hV using hApprox
  have hLt : Tendsto L atTop atTop := tendsto_atTop.mpr fun M ↦
    (eventually_ge_atTop M).mono fun n hn ↦ hn.trans ((Nat.le_succ n).trans (hL n))
  have hWt : Tendsto W atTop atTop := tendsto_atTop.mpr fun M ↦
    (eventually_ge_atTop M).mono fun n hn ↦ hn.trans ((Nat.le_succ n).trans (hW n))
  have hRt : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 0) := by
    have hTop : Tendsto (fun n ↦ t n+b n) atTop (𝓝 0) := by simpa only [add_zero] using ht₀.add hb₀
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
    · exact Eventually.of_forall fun _ ↦ by positivity
    · exact Eventually.of_forall fun n ↦ by
        have h := le_abs_self ((L n:ℝ)/W n-t n)
        linarith only [h,hR n]
  filter_upwards [hGinibre L W hLt hWt hRt (ε/2) (half_pos hε),hsPos] with n hn hsn E hE
  have hV' := (hV n E hE).trans_le (min_le_left _ _)
  have hSum := abs_sub_le ((Y (t n)).real E) ((X (L n) (W n)).real E) (ν.real E)
  rw [abs_sub_comm ((Y (t n)).real E) ((X (L n) (W n)).real E)] at hSum
  rw [show s n=t n from (ite_eq_left hsn).symm]
  exact hSum.trans_lt (by linarith only [hV',hn E hE])

end NHBandPoisson
