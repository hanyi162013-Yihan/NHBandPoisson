module

public import NHBandPoisson.CrossoverCyclicInverseLp

/-! The adjacent inverse-filter vector has bounded moments and
its finite-memory error is geometrically small. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω J E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem memLp_and_eLpNorm_crossoverProdMk_le (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1≤p)
    (u : Ω→E) (v : Ω→F) (hu : MemLp u p μ) (hv : MemLp v p μ) :
    MemLp (fun x ↦ (u x,v x)) p μ ∧
      eLpNorm (fun x ↦ (u x,v x)) p μ≤eLpNorm u p μ+eLpNorm v p μ := by
  let w (x : Ω) := ‖u x‖+‖v x‖
  have hW : MemLp w p μ := hu.norm.add hv.norm
  have hM : AEStronglyMeasurable (fun x ↦ (u x,v x)) μ :=
    hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable
  have hDom (x : Ω) : ‖(u x,v x)‖≤‖w x‖ := by
    rw [Prod.norm_mk,Real.norm_of_nonneg (by dsimp only [w]; positivity)]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨hW.mono hM (ae_of_all _ hDom),(eLpNorm_mono_ae hM (ae_of_all _ hDom)).trans ?_⟩
  have h := eLpNorm_add_le (μ:=μ) (f:=fun x ↦ ‖u x‖) (g:=fun x ↦ ‖v x‖) hp
  rw [eLpNorm_norm u hu.aestronglyMeasurable,eLpNorm_norm v hv.aestronglyMeasurable] at h
  exact h

theorem memLp_and_eLpNorm_crossoverAdjacentInverse_tail_le
    (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1≤p) (prev : J→J)
    (z : J→Ω→E) {v : ℝ} (hv : 0≤v)
    (hz : ∀ i,MemLp (z i) p μ ∧ eLpNorm (z i) p μ≤ENNReal.ofReal v)
    {a b r : ℝ} (hb : 1/2≤b) (ha : |-a/b|≤r) (hr : r<1)
    {K N : ℕ} (hKN : K+1≤N) (i : J) :
    let X₀ (j : J) (x : Ω) := ginibreCyclicLinearFilterInverse prev a b N (fun j ↦ z j x) j
    let Y₀ (K : ℕ) (j : J) (x : Ω) := b⁻¹ • ginibreCyclicGeometricSum prev (-a/b) K (fun j ↦ z j x) j
    let X (x : Ω) := (X₀ (prev i) x,X₀ i x)
    let Y (x : Ω) := (Y₀ K (prev i) x,Y₀ (K+1) i x)
    let B := 4*v/(1-r)^2
    (MemLp X p μ ∧ eLpNorm X p μ≤ENNReal.ofReal B) ∧
    (MemLp Y p μ ∧ eLpNorm Y p μ≤ENNReal.ofReal B) ∧
    (MemLp (X-Y) p μ ∧ eLpNorm (X-Y) p μ≤ENNReal.ofReal (2*B*r^K)) := by
  intro X₀ Y₀ X Y B
  have hN : 0<N := (Nat.succ_pos K).trans_le hKN
  have hr₀ : 0≤r := (abs_nonneg _).trans ha
  let C := 2*v/(1-r)^2
  have hC : 0≤C := by dsimp only [C]; positivity
  have hB : C+C=B := by dsimp only [C,B]; ring
  have hA := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hp prev z hv hz hb ha hr hN
    ((Nat.le_succ K).trans hKN) (prev i)
  have hD := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hp prev z hv hz hb ha hr hN hKN i
  have hCombine {u v : Ω→E} {c d : ℝ} (hc : 0≤c) (hd : 0≤d)
      (hu : MemLp u p μ ∧ eLpNorm u p μ≤ENNReal.ofReal c)
      (hv : MemLp v p μ ∧ eLpNorm v p μ≤ENNReal.ofReal d) :
      MemLp (fun x ↦ (u x,v x)) p μ ∧ eLpNorm (fun x ↦ (u x,v x)) p μ≤ENNReal.ofReal (c+d) := by
    obtain ⟨h₁,h₂⟩ := memLp_and_eLpNorm_crossoverProdMk_le μ hp u v hu.1 hv.1
    exact ⟨h₁,h₂.trans ((add_le_add hu.2 hv.2).trans_eq (ENNReal.ofReal_add hc hd).symm)⟩
  refine ⟨?_,?_,?_⟩
  · rw [← hB]
    exact hCombine hC hC hA.1 hD.1
  · rw [← hB]
    exact hCombine hC hC hA.2.1 hD.2.1
  · have h := hCombine (show 0≤2*C*r^K by positivity) (show 0≤2*C*r^(K+1) by positivity)
        hA.2.2 hD.2.2
    refine ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hPow : r^(K+1)≤r^K := pow_le_pow_of_le_one hr₀ hr.le (Nat.le_succ K)
    rw [← hB]
    calc
      2*C*r^K+2*C*r^(K+1) ≤ 2*C*r^K+2*C*r^K :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hPow (show 0≤2*C by positivity))
      _ = _ := by ring

end NHBandPoisson
