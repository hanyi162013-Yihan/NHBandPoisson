module

public import NHBandPoisson.CrossoverArcSimplexIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The heat-kernel integral over the alternating short-arc simplex
is bounded by the complete simplex mass, with a relative defect
controlled by the omitted portion of the heat period. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def crossoverArcSimplexCoefficient (m : ℕ) (d : ℝ) (h : ℝ→ℝ→ℝ) : ℝ :=
  (∫ a in (0:ℝ)..d, a^m*(∫ b in (0:ℝ)..(d-a),b^m*(d-a-b)*h a b))/(m.factorial:ℝ)^2

private theorem continuous_crossoverArcSimplexInner (m : ℕ) (d : ℝ) (h : ℝ→ℝ→ℝ)
    (hh : Continuous (Function.uncurry h)) :
    Continuous (fun a ↦ ∫ b in (0:ℝ)..(d-a),b^m*(d-a-b)*h a b) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · exact ((continuous_snd.pow m).mul ((continuous_const.sub continuous_fst).sub continuous_snd)).mul hh
  · exact continuous_const.sub continuous_id

theorem crossoverArcSimplexCoefficient_mono (m : ℕ) {d : ℝ} (hd : 0≤d) {h₁ h₂ : ℝ→ℝ→ℝ}
    (h₁c : Continuous (Function.uncurry h₁)) (h₂c : Continuous (Function.uncurry h₂))
    (h : ∀ a∈Icc 0 d,∀ b∈Icc 0 (d-a),h₁ a b≤h₂ a b) :
    crossoverArcSimplexCoefficient m d h₁≤crossoverArcSimplexCoefficient m d h₂ := by
  unfold crossoverArcSimplexCoefficient
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply intervalIntegral.integral_mono_on hd
  · exact ((continuous_id.pow m).mul (continuous_crossoverArcSimplexInner m d h₁ h₁c)).intervalIntegrable _ _
  · exact ((continuous_id.pow m).mul (continuous_crossoverArcSimplexInner m d h₂ h₂c)).intervalIntegrable _ _
  · intro a ha
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.1 _)
    have hh (j : ℝ→ℝ→ℝ) (hc : Continuous (Function.uncurry j)) :
        Continuous (fun b ↦ b^m*(d-a-b)*j a b) :=
      ((continuous_id.pow m).mul (continuous_const.sub continuous_id)).mul
        (hc.comp (continuous_const.prodMk continuous_id))
    apply intervalIntegral.integral_mono_on (sub_nonneg.mpr ha.2)
      ((hh h₁ h₁c).intervalIntegrable _ _) ((hh h₂ h₂c).intervalIntegrable _ _)
    intro b hb
    exact mul_le_mul_of_nonneg_left (h a ha b hb)
      (mul_nonneg (pow_nonneg hb.1 _) (sub_nonneg.mpr hb.2))

theorem crossoverArcSimplexCoefficient_const (m : ℕ) (d C : ℝ) :
    crossoverArcSimplexCoefficient m d (fun _ _ ↦ C)=
      C*(d^(2*m+3)/((2*m+3).factorial:ℝ)) := by
  have h₁ (a b : ℝ) : b^m*(d-a-b)*C=C*(b^m*(d-a-b)) := mul_comm _ _
  have h₂ (a z : ℝ) : a^m*(C*z)=C*(a^m*z) := mul_left_comm _ _ _
  unfold crossoverArcSimplexCoefficient
  simp_rw [h₁,intervalIntegral.integral_const_mul,h₂,intervalIntegral.integral_const_mul,
    mul_div_assoc,integral_crossoverArc_simplex_weight]

def crossoverArcHeatSpan (k : ℝ→ℝ) (a b : ℝ) : ℝ :=
  ∫ x in (1/2+a)..(3/2-b),k x

theorem crossoverArcHeatSpan_eq_shifted (k : ℝ→ℝ) (a b : ℝ) :
    crossoverArcHeatSpan k a b=∫ z in (0:ℝ)..(1-a-b), k (1/2+a+z) := by
  unfold crossoverArcHeatSpan
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  congr 1
  ring

theorem continuous_crossoverArcHeatSpan {k : ℝ→ℝ} (hk : Continuous k) :
    Continuous (Function.uncurry (crossoverArcHeatSpan k)) := by
  let P (x : ℝ) := ∫ t in (0:ℝ)..x,k t
  have hP : Continuous P := intervalIntegral.continuous_primitive hk.intervalIntegrable 0
  have h (x : ℝ × ℝ) : crossoverArcHeatSpan k x.1 x.2=P (3/2-x.2)-P (1/2+x.1) := by
    have ht := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hk.intervalIntegrable 0 (1/2+x.1)) (hk.intervalIntegrable _ (3/2-x.2))
    change P (1/2+x.1)+crossoverArcHeatSpan k x.1 x.2=P (3/2-x.2) at ht
    linarith
  change Continuous (fun x : ℝ × ℝ ↦ crossoverArcHeatSpan k x.1 x.2)
  simp_rw [h]
  exact (hP.comp (continuous_const.sub continuous_snd)).sub
    (hP.comp (continuous_const.add continuous_fst))

private theorem crossoverArcHeatSpan_bounds {k : ℝ→ℝ} (hk : Continuous k)
    (hk₀ : ∀ x,0≤k x) (hPeriod : Function.Periodic k 1) (hMass : (∫ x in (0:ℝ)..1,k x)=1)
    {d H a b : ℝ} (hd : d≤1) (hH : 0≤H) (ha : a∈Icc 0 d) (hb : b∈Icc 0 (d-a))
    (hTail : ∀ x∈Icc (3/2-d) (3/2+d),k x≤H) :
    0≤crossoverArcHeatSpan k a b ∧ 1-d*H≤crossoverArcHeatSpan k a b ∧ crossoverArcHeatSpan k a b≤1 := by
  let x := 1/2+a
  let y := 3/2-b
  let z := 3/2+a
  have hxy : x≤y := by unfold x y; linarith [hb.2]
  have hyz : y≤z := by unfold y z; linarith [ha.1,hb.1]
  have hAll : (∫ t in x..z,k t)=1 := by
    have hZ : z=x+1 := by unfold z x; ring
    rw [hZ,hPeriod.intervalIntegral_add_eq x 0,zero_add,hMass]
  have hSeg :
      crossoverArcHeatSpan k a b+(∫ t in y..z,k t)=1 :=
    (intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable x y)
      (hk.intervalIntegrable y z)).trans hAll
  have hPos : 0≤∫ t in y..z,k t :=
    intervalIntegral.integral_nonneg hyz (fun t _ ↦ hk₀ t)
  have hLast : (∫ t in y..z,k t)≤d*H := by
    calc
      _ ≤ ∫ _t in y..z,H := intervalIntegral.integral_mono_on hyz
        (hk.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun t ht ↦
          hTail t ⟨(by unfold y at ht; linarith [ht.1,hb.2,ha.1]),
            (by unfold z at ht; linarith [ht.2,ha.2])⟩
      _ = (a+b)*H := by rw [intervalIntegral.integral_const,smul_eq_mul]; unfold y z; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hb.2]) hH
  exact ⟨intervalIntegral.integral_nonneg hxy (fun t _ ↦ hk₀ t),
    by linarith [hSeg,hLast],by linarith [hSeg,hPos]⟩

theorem crossoverArcHeatSimplexCoefficient_bounds (m : ℕ) {k : ℝ→ℝ} (hk : Continuous k)
    (hk₀ : ∀ x,0≤k x) (hPeriod : Function.Periodic k 1) (hMass : (∫ x in (0:ℝ)..1,k x)=1)
    {d H : ℝ} (hd : 0≤d) (hd₁ : d≤1) (hH : 0≤H)
    (hTail : ∀ x∈Icc (3/2-d) (3/2+d),k x≤H) :
    let A := crossoverArcSimplexCoefficient m d (crossoverArcHeatSpan k)
    let B := d^(2*m+3)/((2*m+3).factorial:ℝ)
    0≤A ∧ (1-d*H)*B≤A ∧ A≤B := by
  intro A B
  have hK := continuous_crossoverArcHeatSpan hk
  have h (a : ℝ) (ha : a∈Icc 0 d) (b : ℝ) (hb : b∈Icc 0 (d-a)) :=
    crossoverArcHeatSpan_bounds hk hk₀ hPeriod hMass hd₁ hH ha hb hTail
  have h0 := crossoverArcSimplexCoefficient_mono m hd continuous_const hK (fun a ha b hb ↦ (h a ha b hb).1)
  have h1 := crossoverArcSimplexCoefficient_mono m hd continuous_const hK (fun a ha b hb ↦ (h a ha b hb).2.1)
  have h2 := crossoverArcSimplexCoefficient_mono m hd hK continuous_const (fun a ha b hb ↦ (h a ha b hb).2.2)
  rw [crossoverArcSimplexCoefficient_const,zero_mul] at h0
  rw [crossoverArcSimplexCoefficient_const] at h1
  rw [crossoverArcSimplexCoefficient_const,one_mul] at h2
  exact ⟨h0,h1,h2⟩

end NHBandPoisson
