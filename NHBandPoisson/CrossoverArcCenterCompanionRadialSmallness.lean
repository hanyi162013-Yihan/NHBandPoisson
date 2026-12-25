module

public import NHBandPoisson.CrossoverArcCompanionRadialMeasurable
public import NHBandPoisson.CrossoverArcCompanionRegularRadial

/-! The microscopic site-dependent companion source gives radial means
that are uniformly close to one on every small centered path chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "Ω[" l "]" => RingIncrements (l+1)×(Fin (l+1)→ℝ)

def crossoverArcCenterCompanionRadialReferenceMean {l : ℕ} (k : ℕ)
    (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ) (a : J[l]→ℂ) (x : Ω[l]) : J[l]→ℂ :=
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let y (i : J[l]) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let g (i : J[l]) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  crossoverArcCompanionRadialMean k (fun i ↦ ε*a i) g (ε*w) y

theorem measurable_crossoverArcCenterCompanionRadialReferenceMean {l : ℕ} (k : ℕ)
    (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ) (a : J[l]→ℂ) :
    Measurable (crossoverArcCenterCompanionRadialReferenceMean k W w d m a) :=
  measurable_crossoverArcCompanionRadialMean_on_centerReference k _ _ _ W m

set_option maxHeartbeats 6000000 in
theorem exists_eventually_crossoverArcCenterCompanionRadialReferenceMean_sub_one_le
    (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    (w : ℂ) (d : ℝ) (a : ∀ n,J[l n]→ℂ) {B : ℝ} (_hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    ∃ η>0,∀ m,∀ H≥0,∀ ρ>0,ρ≤η →
      ∀ᶠ n in atTop,∀ x : Ω[l n],
        crossoverArcCenterReferencePaths (W n) m x ∈ crossoverArcReferencePathChart (l n) H ρ →
        ∀ i,‖crossoverArcCenterCompanionRadialReferenceMean (k n) (W n) w d m (a n) x i-1‖≤ρ := by
  obtain ⟨η,r,C,hη,hr,hr',hC,N,hRadial⟩ := exists_crossoverArcCompanionRadialMean_regular
  let ε (n : ℕ) := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
  let g (n : ℕ) (i : J[l n]) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let V (n : ℕ) := (ε n*(B+‖w‖))^2
  have hε₀ (n : ℕ) : 0≤ε n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hProduct : Tendsto (fun n ↦ (l n+1:ℝ)*W n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_left (hW n).le (le_add_of_nonneg_left (Nat.cast_nonneg _))) hWidth
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hProduct)
  have hV : Tendsto V atTop (𝓝 0) := by
    have h := (hε.mul_const (B+‖w‖)).pow 2
    simpa only [V,zero_mul,zero_pow (by norm_num : (2:ℕ)≠0)] using h
  have hRate : Tendsto (fun n ↦ r^(k n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hAll : Tendsto (fun n ↦ 2*V n+2*r^(k n+1)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hV.const_mul 2).add (hRate.const_mul 2)
  have hSource (n : ℕ) (i : J[l n]) :
      ‖(ε n:ℂ)*a n i+((ε n:ℂ)*w)*g n i‖^2≤V n := by
    rw [mul_assoc,← mul_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hε₀ n)]
    have hg : ‖w*g n i‖≤‖w‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_crossoverArcIntervalMark_le_one d _)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (ha n i) hg)) (hε₀ n)
  refine ⟨η/2,half_pos hη,?_⟩
  intro m H hH ρ hρ hρ'
  filter_upwards [hk.eventually_ge_atTop N,hV.eventually_le_const (by norm_num : 0<(1/2:ℝ)),
    hAll.eventually_le_const hρ] with n hn hVn hEn
  intro x hx
  let y (i : J[l n]) := crossoverRankOneScalarReference 0 (W n) x.2 i+crossoverRankOneWindingMean (l n+1) m
  have hy (i : J[l n]) : |y i|≤ρ := by
    have h := hx.2 i
    change |crossoverArcPathMeshIncrement (l n) (ringIncrementPathReadout (l n+1) 1 x.1) i|+
      |crossoverArcPathMeshIncrement (l n) (crossoverRankOneScalarReferencePath 0 (W n) x.2+
        crossoverWindingPath m) i|≤ρ at h
    rw [crossoverArcPathMeshIncrement_logReadout,crossoverArcPathMeshIncrement_angularReference] at h
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
  intro i
  have hyPair : |y ((finRotate (l n+1)).symm i)|+|y i|≤η := by
    have h := add_le_add (hy ((finRotate (l n+1)).symm i)) (hy i)
    linarith only [h,hρ']
  have hRad := hRadial (k n) hn (l n) (fun i ↦ (ε n:ℂ)*a n i) (g n) ((ε n:ℂ)*w) y i
    ((hSource n i).trans hVn) hyPair
  exact hRad.2.2.trans ((add_le_add (mul_le_mul_of_nonneg_left (hSource n i) (by norm_num)) le_rfl).trans hEn)

end NHBandPoisson
