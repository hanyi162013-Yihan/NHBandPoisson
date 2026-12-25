module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Strictly causal step approximation of a continuous Volterra
kernel. The discarded diagonal cells have small two-dimensional
Lebesgue measure. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def crossoverUnitSquareMeasure : Measure (ℝ×ℝ) :=
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  ν.prod ν

theorem crossoverUnitSquareMeasure_univ : crossoverUnitSquareMeasure univ=1 := by
  rw [crossoverUnitSquareMeasure,← univ_prod_univ,Measure.prod_prod]
  simp [Real.volume_Icc]

theorem ae_crossoverUnitSquareMeasure :
    ∀ᵐ x ∂crossoverUnitSquareMeasure, x∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  have h := ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
  exact h.mono fun x hx ↦ h.mono fun y hy ↦ ⟨hx,hy⟩

theorem crossoverUnitSquareMeasure_diagonalStrip_le {h : ℝ} :
    crossoverUnitSquareMeasure {p | |p.1-p.2|≤h}≤ENNReal.ofReal (2*h) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  have hν : ν univ=1 := by simp [ν,Real.volume_Icc]
  let J : Set (ℝ×ℝ) := {p | |p.1-p.2|≤h}
  have hJ : MeasurableSet J := measurableSet_le (by fun_prop : Measurable (fun p : ℝ×ℝ ↦ |p.1-p.2|)) measurable_const
  have hSection (s : ℝ) : Prod.mk s ⁻¹' J=Icc (s-h) (s+h) := by
    ext t
    change (|s-t|≤h ↔ s-h≤t ∧ t≤s+h)
    rw [abs_le]
    constructor
    · intro ht
      exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    · intro ht
      exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  change (ν.prod ν) J≤_
  rw [Measure.prod_apply hJ]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (2*h) ∂ν := by
      apply lintegral_mono
      intro s
      dsimp only
      rw [hSection]
      refine (Measure.restrict_le_self (Icc (s-h) (s+h))).trans_eq ?_
      rw [Real.volume_Icc]
      congr 1
      ring
    _ = _ := by rw [lintegral_const,hν,mul_one]

/-- The squared kernel error is the sum of a uniform approximation
term and the contribution of the removed diagonal cells. -/
theorem crossoverCausalStepKernel_sq_error_le
    {E : Type*} [SeminormedAddCommGroup E] (f g : ℝ×ℝ → E) (cell : ℝ → ℕ)
    (hMon : MonotoneOn cell (Icc 0 1)) {h ε M : ℝ}
    (hCell : ∀ s∈Icc (0:ℝ) 1, ∀ t∈Icc (0:ℝ) 1, cell s=cell t → |s-t|≤h)
    (hBound : ∀ p∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, ‖f p‖≤M)
    (hApprox : ∀ p∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, ‖f p-g p‖≤ε) :
    (∫⁻ p : ℝ×ℝ, ENNReal.ofReal (‖(if p.2<p.1 then f p else 0)-
        (if cell p.2<cell p.1 then g p else 0)‖^2) ∂crossoverUnitSquareMeasure)≤
      ENNReal.ofReal (ε^2)+ENNReal.ofReal (M^2)*ENNReal.ofReal (2*h) := by
  let S : Set (ℝ×ℝ) := {p | |p.1-p.2|≤h}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop : Measurable (fun p : ℝ×ℝ ↦ |p.1-p.2|)) measurable_const
  have hDom : ∀ᵐ p : ℝ×ℝ ∂crossoverUnitSquareMeasure,
      ENNReal.ofReal (‖(if p.2<p.1 then f p else 0)-(if cell p.2<cell p.1 then g p else 0)‖^2)≤
        ENNReal.ofReal (ε^2)+S.indicator (fun _ ↦ ENNReal.ofReal (M^2)) p := by
    filter_upwards [ae_crossoverUnitSquareMeasure] with p hp
    by_cases ht : p.2<p.1
    · rw [ite_eq_left ht]
      by_cases hc : cell p.2<cell p.1
      · rw [ite_eq_left hc]
        exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hApprox p hp) _)).trans
          le_self_add
      · rw [ite_eq_right hc,sub_zero]
        have hEq : cell p.1=cell p.2 := le_antisymm (le_of_not_gt hc) (hMon hp.2 hp.1 ht.le)
        have hpS : p∈S := hCell p.1 hp.1 p.2 hp.2 hEq
        rw [indicator_of_mem hpS]
        exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hBound p hp) _)).trans
          le_add_self
    · have hc : ¬cell p.2<cell p.1 := not_lt.mpr (hMon hp.1 hp.2 (le_of_not_gt ht))
      simp [ite_eq_right ht,ite_eq_right hc]
  refine (lintegral_mono_ae hDom).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,crossoverUnitSquareMeasure_univ,mul_one,
    lintegral_indicator_const hS]
  exact add_le_add_right (mul_le_mul' le_rfl crossoverUnitSquareMeasure_diagonalStrip_le) _

def crossoverCausalCell (n : ℕ) (t : ℝ) : ℕ :=
  ⌊(n+1:ℝ)*t⌋₊

def crossoverCausalNode (n : ℕ) (t : ℝ) : ℝ :=
  (crossoverCausalCell n t:ℝ)/(n+1)

theorem crossoverCausalNode_bounds (n : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    crossoverCausalNode n t∈Icc (0:ℝ) 1 ∧
      0≤t-crossoverCausalNode n t ∧ t-crossoverCausalNode n t<1/(n+1) := by
  have hn : 0<(n+1:ℝ) := by positivity
  have h₁ : crossoverCausalNode n t≤t := by
    apply (div_le_iff₀ hn).mpr
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hn.le ht.1)
  have h₂ := Nat.lt_floor_add_one ((n+1:ℝ)*t)
  refine ⟨⟨by unfold crossoverCausalNode; positivity,h₁.trans ht.2⟩,sub_nonneg.mpr h₁,?_⟩
  apply (lt_div_iff₀ hn).mpr
  rw [sub_mul,crossoverCausalNode,div_mul_cancel₀ _ hn.ne',mul_comm t]
  exact sub_lt_iff_lt_add.mpr (by simpa only [crossoverCausalCell,add_comm] using h₂)

/-- A rectangular step kernel with the cells on the lattice diagonal
discarded. It is strictly lower triangular in the cell coordinates. -/
def crossoverCausalStepKernel {E : Type*} [Zero E] (n : ℕ) (f : ℝ×ℝ → E)
    (x : ℝ×ℝ) : E :=
  if crossoverCausalCell n x.2 < crossoverCausalCell n x.1 then
    f (crossoverCausalNode n x.1,crossoverCausalNode n x.2)
  else 0

theorem tendsto_crossoverCausalStepKernel_squaredError
    {E : Type*} [SeminormedAddCommGroup E] (f : ℝ×ℝ → E)
    (hf : ContinuousOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) :
    Filter.Tendsto (fun n ↦ ∫⁻ p : ℝ×ℝ, ENNReal.ofReal
        (‖(if p.2<p.1 then f p else 0)-crossoverCausalStepKernel n f p‖^2)
          ∂crossoverUnitSquareMeasure) Filter.atTop (𝓝 0) := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let h (n : ℕ) : ℝ := 1/(n+1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK₀ : K.Nonempty := ⟨(0,0),by simp [K]⟩
  obtain ⟨x,hx,hX⟩ := hK.exists_isMaxOn hK₀ hf.norm
  let M := ‖f x‖
  have hU := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf)
  have ht : Filter.Tendsto h Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hErr : Filter.Tendsto (fun n ↦ ENNReal.ofReal ((h n)^2)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,zero_pow (by decide : (2:ℕ)≠0)] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.pow 2)
  have ht' : Filter.Tendsto (fun n ↦ ENNReal.ofReal (2*h n)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.const_mul 2)
  have hMesh : Filter.Tendsto (fun n ↦ ENNReal.ofReal (M^2)*ENNReal.ofReal (2*h n))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (M^2)) ht' (Or.inr ENNReal.ofReal_ne_top)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε₂ : 0<ε/2 := ENNReal.div_pos (ne_of_gt hε) (by norm_num)
  obtain ⟨m,hm⟩ := (ENNReal.tendsto_nhds_zero.1 hErr (ε/2) hε₂).exists
  obtain ⟨δ,hδ,Hδ⟩ := hU (h m) (by unfold h; positivity)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hMesh (ε/2) hε₂),
      ht.eventually_lt_const hδ] with n hn hnδ
  have hBound (p : ℝ×ℝ) (hp : p∈K) :
      ‖f p-f (crossoverCausalNode n p.1,crossoverCausalNode n p.2)‖≤h m := by
    obtain ⟨hp₁,hp₁',hp₁''⟩ := crossoverCausalNode_bounds n hp.1
    obtain ⟨hp₂,hp₂',hp₂''⟩ := crossoverCausalNode_bounds n hp.2
    rw [← dist_eq_norm]
    apply (Hδ p hp (crossoverCausalNode n p.1,crossoverCausalNode n p.2) ⟨hp₁,hp₂⟩ ?_).le
    simp only [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hp₁',abs_of_nonneg hp₂',max_lt_iff]
    exact ⟨hp₁''.trans hnδ,hp₂''.trans hnδ⟩
  have hSame (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (t : ℝ) (ht : t∈Icc (0:ℝ) 1)
      (heq : crossoverCausalCell n s=crossoverCausalCell n t) : |s-t|≤h n := by
    have hEq : crossoverCausalNode n s=crossoverCausalNode n t := by unfold crossoverCausalNode; rw [heq]
    obtain ⟨_,hs₁,hs₂⟩ := crossoverCausalNode_bounds n hs
    obtain ⟨_,ht₁,ht₂⟩ := crossoverCausalNode_bounds n ht
    rw [hEq] at hs₁ hs₂
    exact abs_le.mpr ⟨by linarith only [hs₁,ht₂],by linarith only [hs₂,ht₁]⟩
  refine (crossoverCausalStepKernel_sq_error_le f
    (fun x ↦ f (crossoverCausalNode n x.1,crossoverCausalNode n x.2)) (crossoverCausalCell n)
    (fun x _ y _ hxy ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity)))
    hSame hX hBound).trans ?_
  exact (add_le_add hm hn).trans_eq (ENNReal.add_halves ε)

end NHBandPoisson
