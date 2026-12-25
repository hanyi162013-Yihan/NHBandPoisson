module

public import NHBandPoisson.CrossoverAdjacentWickVariance
public import NHBandPoisson.CrossoverAdjacentWickARReadout
public import NHBandPoisson.CrossoverScalarUnpinnedCovarianceLimit

/-! The long-run variance of an adjacent Wick cubic is a finite
contraction with the two-sided scalar AR lag factors. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
variable (a : B→Fin 3→Fin 2) (u : B→Fin 3→I)

def crossoverAdjacentWickARContraction (c : B→ℝ) (F : (Fin 3→Fin 3)→ℝ) : ℝ :=
  ∑ b,∑ b',c b*c b'*(∑ e : Equiv.Perm (Fin 3),
    if ∀ i,u b i=u b' (e i) then
      F (fun i ↦ crossoverAdjacentLagOffset (a b i) (a b' (e i))) else 0)

omit [Fintype I] in
theorem tendsto_crossoverAdjacentWickARContraction {c : ℕ→B→ℝ} {c₀ : B→ℝ}
    {F : ℕ→(Fin 3→Fin 3)→ℝ} {F₀ : (Fin 3→Fin 3)→ℝ}
    (hc : ∀ b,Tendsto (fun n ↦ c n b) atTop (𝓝 (c₀ b)))
    (hF : ∀ d,Tendsto (fun n ↦ F n d) atTop (𝓝 (F₀ d))) :
    Tendsto (fun n ↦ crossoverAdjacentWickARContraction a u (c n) (F n)) atTop
      (𝓝 (crossoverAdjacentWickARContraction a u c₀ F₀)) := by
  unfold crossoverAdjacentWickARContraction
  refine tendsto_finsetSum _ fun b _ ↦ tendsto_finsetSum _ fun b' _ ↦
    ((hc b).mul (hc b')).mul (tendsto_finsetSum _ fun e _ ↦ ?_)
  split_ifs
  · exact hF _
  · exact tendsto_const_nhds

set_option maxHeartbeats 6200000 in
theorem integral_sq_crossoverAdjacentWickScore_AR (c : B→ℝ) (q : ℝ) (n : ℕ) (hn : 0<n)
    (hr : |crossoverScalarARParameter q|<1) :
    let L := n+1
    let w := crossoverScalarARWeight q L
    let v := crossoverScalarFilterVariance L w/(1+(crossoverScalarARParameter q)^L)
    let μ := Measure.pi (fun _ : Fin L×I ↦ gaussianReal 0 1)
    (∫ x,(crossoverAdjacentWickScore c a u w L x)^2 ∂μ)=
      v^3*crossoverAdjacentWickARContraction a u c
        (fun d ↦ crossoverCyclicLagTriple (crossoverScalarARParameter q) n d) := by
  intro L w v μ
  let C (h : Fin L) := crossoverScalarFilterLagCovariance L w h.val
  let f (b b' : B) (e : Equiv.Perm (Fin 3)) (h : Fin L) :=
    ∏ i, if u b i=u b' (e i) then
      C (h+Fin.ofNat L (a b i).val-Fin.ofNat L (a b' (e i)).val) else 0
  rw [integral_sq_crossoverAdjacentWickScore]
  change (∑ h : Fin L,∑ b,∑ b',c b*c b'*(∑ e,f b b' e h))=_
  rw [Finset.sum_comm]
  unfold crossoverAdjacentWickARContraction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  have hLeft :
      (∑ h,c b*c b'*(∑ e,f b b' e h))=(c b*c b')*(∑ e,∑ h,f b b' e h) := by
    calc
      _ = (c b*c b')*(∑ h,∑ e,f b b' e h) := by rw [Finset.mul_sum]
      _ = _ := congrArg (fun z ↦ (c b*c b')*z) Finset.sum_comm
  have hTerm (e : Equiv.Perm (Fin 3)) :
      (∑ h,f b b' e h)=v^3*(if ∀ i,u b i=u b' (e i) then
        crossoverCyclicLagTriple (crossoverScalarARParameter q) n
          (fun i ↦ crossoverAdjacentLagOffset (a b i) (a b' (e i))) else 0) := by
    by_cases h : ∀ i,u b i=u b' (e i)
    · rw [ite_eq_left h]
      simpa only [f,h,ite_true,C,Function.comp_apply] using
        sum_prod_crossoverAdjacentWickAR_lag q n hn hr (a b) (a b' ∘ e)
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [ite_eq_right h,mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [hLeft]
  simp_rw [hTerm,← Finset.mul_sum]
  ring

set_option maxHeartbeats 8500000 in
theorem tendsto_integral_sq_crossoverAdjacentWickScore_AR {δ q₀ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (c : ℕ→B→ℝ) (c₀ : B→ℝ)
    (hc : ∀ b,Tendsto (fun n ↦ c n b) atTop (𝓝 (c₀ b))) :
    Tendsto (fun n ↦ ∫ x,(crossoverAdjacentWickScore (c n) a u
      (crossoverScalarARWeight (q n) (L n)) (L n) x)^2
      ∂Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1))
      atTop (𝓝 ((crossoverScalarInfiniteVariance q₀)^3*
        crossoverAdjacentWickARContraction a u c₀
          (crossoverAdjacentCubicLagFactors (crossoverScalarARParameter q₀)))) := by
  let N n := L n-1
  let r n := crossoverScalarARParameter (q n)
  let r₀ := crossoverScalarARParameter q₀
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [(tendsto_atTop.1 hL) (j+1)] with n hn
    unfold N
    omega
  have hR : Tendsto r atTop (𝓝 r₀) :=
    (continuousAt_crossoverScalarARParameter h₀ hδ hδ' h₀').tendsto.comp hq
  have hR₀ : |r₀|<1 :=
    (crossoverScalarAR_coefficients h₀ hδ hδ' h₀').2.1.trans_lt (by linarith)
  have hV := (tendsto_crossoverScalarAR_unpinned_covariance hδ hδ' h₀ h₀' q hq hBulk N hN).1
  have hNp : Tendsto (fun n ↦ N n+1) atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hN
  have hD := (tendsto_pow_varying_crossoverCompact hR hR₀ hNp).const_add (1:ℝ)
  rw [add_zero] at hD
  have hC := tendsto_crossoverAdjacentWickARContraction a u hc (fun d ↦ tendsto_crossoverCyclicLagTriple hR hR₀ hN d)
  have h := ((hV.div hD one_ne_zero).pow 3).mul hC
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hBulk,(tendsto_atTop.1 hL) 2] with n hn hLn
  have hEq : L n=N n+1 := by unfold N; omega
  have hPos : 0<N n := by unfold N; omega
  have hRn : |r n|<1 := (crossoverScalarAR_coefficients hn.1 hδ hδ' hn.2).2.1.trans_lt (by linarith)
  rw [hEq]
  exact (integral_sq_crossoverAdjacentWickScore_AR a u (c n) (q n) (N n) hPos hRn).symm

end NHBandPoisson
