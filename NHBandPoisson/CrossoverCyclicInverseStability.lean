module

public import NHBandPoisson.CrossoverCyclicInverseLp
public import NHBandPoisson.CrossoverCompactCubicCouplingBound

/-! The cyclic inverse is uniformly Lipschitz in its coefficients on
strict contraction ranges. The resolvent identity preserves marginal
moment bounds without estimating derivatives of the cyclic powers. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω J E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem memLp_and_eLpNorm_crossoverCyclicInverse_parameter_sub_le
    (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1≤p) (prev : J→J)
    (z : J→Ω→E) {v : ℝ} (hv : 0≤v)
    (hz : ∀ i,MemLp (z i) p μ ∧ eLpNorm (z i) p μ≤ENNReal.ofReal v)
    {a b c d r : ℝ} (hb : 1/2≤b) (hd : 1/2≤d)
    (ha : |-a/b|≤r) (hc : |-c/d|≤r) (hr : r<1)
    {N : ℕ} (hN : 0<N) (hCycle : ∀ i,prev^[N] i=i) (i : J) :
    let X (x : Ω) := ginibreCyclicLinearFilterInverse prev a b N (fun j ↦ z j x) i
    let Y (x : Ω) := ginibreCyclicLinearFilterInverse prev c d N (fun j ↦ z j x) i
    MemLp (X-Y) p μ ∧
      eLpNorm (X-Y) p μ≤ENNReal.ofReal ((2/(1-r)^2)^2*v*(|c-a|+|d-b|)) := by
  intro X Y
  let P := ginibreCyclicLinearFilter (E:=E) prev a b
  let Q := ginibreCyclicLinearFilter (E:=E) prev c d
  let S := ginibreCyclicLinearFilterInverse (E:=E) prev a b N
  let T := ginibreCyclicLinearFilterInverse (E:=E) prev c d N
  let w (x : Ω) (j : J) := z j x
  let D := 2/(1-r)^2
  let B := 2*v/(1-r)^2
  let e := |c-a|+|d-b|
  have hB : 0≤B := by dsimp only [B]; positivity
  have he : 0≤e := by dsimp only [e]; positivity
  have hSL : Function.LeftInverse S P := (ginibreCyclicLinearFilter_leftRightInverse
    prev a b N hN hCycle (by linarith) (ha.trans_lt hr)).1
  have hTR : Function.RightInverse T Q := (ginibreCyclicLinearFilter_leftRightInverse
    prev c d N hN hCycle (by linarith) (hc.trans_lt hr)).2
  let f (j : J) (x : Ω) := (c-a) • T (w x) (prev j)+(d-b) • T (w x) j
  have hTerm (j : J) : MemLp (fun x ↦ T (w x) j) p μ ∧
      eLpNorm (fun x ↦ T (w x) j) p μ≤ENNReal.ofReal B :=
    (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hp prev z hv hz hd hc hr hN (Nat.zero_le N) j).1
  have hScaled (α : ℝ) (j : J) :
      MemLp (α • (fun x ↦ T (w x) j)) p μ ∧
        eLpNorm (α • (fun x ↦ T (w x) j)) p μ≤ENNReal.ofReal (|α| * B) := by
    refine ⟨(hTerm j).1.const_smul _,?_⟩
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' le_rfl (hTerm j).2
  have hf (j : J) : MemLp (f j) p μ ∧ eLpNorm (f j) p μ≤ENNReal.ofReal (B*e) := by
    have h₁ := hScaled (c-a) (prev j)
    have h₂ := hScaled (d-b) j
    refine ⟨h₁.1.add h₂.1,(eLpNorm_add_le hp).trans ((add_le_add h₁.2 h₂.2).trans_eq ?_)⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [e]
    ring
  have hFilter (x : Ω) (j : J) : Q (T (w x)) j-P (T (w x)) j=f j x := by
    simp only [P,Q,f,ginibreCyclicLinearFilter,sub_smul]
    abel
  have hRes (x : Ω) : (X-Y) x=S (fun j ↦ f j x) i := by
    change S (w x) i-T (w x) i=_
    calc
      _ = S (Q (T (w x))) i-S (P (T (w x))) i := by rw [hTR (w x),hSL (T (w x))]
      _ = _ := by
        dsimp only [S]
        rw [ginibreCyclicLinearFilterInverse_sub]
        congr 1
        funext j
        exact hFilter x j
  have h := (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hp prev f
    (mul_nonneg hB he) hf hb ha hr hN (Nat.zero_le N) i).1
  have hRes' : X-Y=fun x ↦ S (fun j ↦ f j x) i := funext hRes
  rw [hRes']
  refine ⟨h.1,h.2.trans_eq ?_⟩
  congr 1
  change 2*(B*e)/(1-r)^2=D^2*v*e
  dsimp only [D,B]
  ring

end NHBandPoisson
