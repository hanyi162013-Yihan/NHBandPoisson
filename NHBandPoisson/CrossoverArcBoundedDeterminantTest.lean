module

public import NHBandPoisson.CrossoverArcCouplingWeakTests
public import NHBandPoisson.CrossoverArcBridgeResponseLp

/-! A bounded continuous determinant test that equals the determinant
on an expanding disk. -/

@[expose] public noncomputable section

open Filter
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

def crossoverArcDeterminantClip (R : ℝ) (z : ℂ) : ℂ :=
  ((R/(max R ‖z‖):ℝ):ℂ)*z

theorem continuous_crossoverArcDeterminantClip {R : ℝ} (hR : 0<R) :
    Continuous (crossoverArcDeterminantClip R) :=
  (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm)
    (fun z ↦ (hR.trans_le (le_max_left R ‖z‖)).ne'))).mul continuous_id

theorem norm_crossoverArcDeterminantClip_le {R : ℝ} (hR : 0<R) (z : ℂ) :
    ‖crossoverArcDeterminantClip R z‖≤R ∧ ‖crossoverArcDeterminantClip R z‖≤‖z‖ := by
  have hM : 0<max R ‖z‖ := hR.trans_le (le_max_left _ _)
  have hS : 0≤R/max R ‖z‖ := div_nonneg hR.le hM.le
  unfold crossoverArcDeterminantClip
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hS]
  refine ⟨?_,mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hM).mpr (le_max_left _ _))⟩
  calc
    _ ≤ R/max R ‖z‖*max R ‖z‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) hS
    _ = R := div_mul_cancel₀ _ hM.ne'

theorem crossoverArcDeterminantClip_eq_self {R : ℝ} (hR : 0<R) {z : ℂ} (hz : ‖z‖≤R) :
    crossoverArcDeterminantClip R z=z := by
  simp [crossoverArcDeterminantClip,max_eq_left hz,hR.ne']

def crossoverArcBoundedDeterminantTest (R : ℝ) (hR : 0<R) : ℂ→ᵇℂ where
  toFun := crossoverArcDeterminantClip R
  continuous_toFun := continuous_crossoverArcDeterminantClip hR
  map_bounded' := ⟨2*R,fun x y ↦ by
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_crossoverArcDeterminantClip_le hR x).1 (norm_crossoverArcDeterminantClip_le hR y).1)⟩

end NHBandPoisson
