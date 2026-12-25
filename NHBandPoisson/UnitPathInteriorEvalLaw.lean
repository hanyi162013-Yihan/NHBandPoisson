module

public import NHBandPoisson.UnitDyadicPathLaw
public import NHBandPoisson.ProbabilityMeasureMapFamily
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The laws on strictly ordered interior evaluation times determine
a continuous path law, including at the two endpoints. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem probabilityMeasure_eq_of_ordered_interior_path_eval {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P Q : ProbabilityMeasure C(unitInterval,E)}
    (h : ∀ (m : ℕ) (t : Fin (m+1)→unitInterval), StrictMono t →
      0<(t 0:ℝ) → (t (Fin.last m):ℝ)<1 →
      P.map (fun f : C(unitInterval,E) ↦ fun i ↦ f (t i))=
      Q.map (fun f : C(unitInterval,E) ↦ fun i ↦ f (t i))) : P=Q := by
  apply probabilityMeasure_eq_of_unitDyadicEval
  intro m
  let a (n : ℕ) : ℝ := (n+3:ℝ)⁻¹
  have ha (n : ℕ) : 0<a n := by unfold a; positivity
  have ha' (n : ℕ) : a n≤1/3 := by
    unfold a
    rw [← one_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<3)).mpr
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hscale (n : ℕ) : 0<1-2*a n := by linarith only [ha' n]
  let t (n : ℕ) (i : Fin (2^m+1)) : unitInterval :=
    ⟨(1-2*a n)*(unitDyadicGrid m i:ℝ)+a n,by
      have hLower := (unitDyadicGrid m i).2.1
      have hUpper := (unitDyadicGrid m i).2.2
      have h₀ := mul_nonneg (hscale n).le hLower
      have h₁ := mul_le_mul_of_nonneg_left hUpper (hscale n).le
      rw [mul_one] at h₁
      exact ⟨by linarith only [ha n,h₀],by linarith only [ha n,h₁]⟩⟩
  have hStrict (n : ℕ) : StrictMono (t n) := by
    intro i j hij
    have he : (unitDyadicGrid m i:ℝ)<(unitDyadicGrid m j:ℝ) := by
      simp only [unitDyadicGrid_val]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left he (hscale n)) le_rfl
  have hFirst (n : ℕ) : 0<(t n 0:ℝ) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (hscale n).le (unitDyadicGrid m 0).2.1) (ha n)
  have hLast (n : ℕ) : (t n (Fin.last (2^m)):ℝ)<1 := by
    have hBound := mul_le_mul_of_nonneg_left (unitDyadicGrid m (Fin.last (2^m))).2.2 (hscale n).le
    rw [mul_one] at hBound
    change (1-2*a n)*(unitDyadicGrid m (Fin.last (2^m)):ℝ)+a n<1
    linarith only [hBound,ha n]
  have hA : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
  have hTimes : Tendsto t atTop (𝓝 (unitDyadicGrid m)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_subtype_rng.mpr
    have he := (((tendsto_const_nhds (x:=(1:ℝ))).sub (hA.const_mul 2)).mul_const
      (unitDyadicGrid m i:ℝ)).add hA
    simpa only [mul_zero,sub_zero,one_mul,add_zero] using he
  let F (p : (Fin (2^m+1)→unitInterval)×C(unitInterval,E)) (i : Fin (2^m+1)) := p.2 (p.1 i)
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    exact continuous_eval.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))
  have hM := continuous_probabilityMeasure_map_family hF
  apply tendsto_nhds_unique ((hM.tendsto (unitDyadicGrid m,P)).comp
    (hTimes.prodMk_nhds (tendsto_const_nhds (x:=P))))
  refine ((hM.tendsto (unitDyadicGrid m,Q)).comp
    (hTimes.prodMk_nhds (tendsto_const_nhds (x:=Q)))).congr fun n ↦ ?_
  exact (h (2^m) (t n) (hStrict n) (hFirst n) (hLast n)).symm

end NHBandPoisson
