module

public import NHBandPoisson.HolomorphicDiskBounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The Wirtinger derivative in polar coordinates for a real smooth
complex-valued function. -/

@[expose] public noncomputable section

open Complex

namespace NHBandPoisson

def crossoverWirtingerBar (g : ℂ→ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ g z 1+I*fderiv ℝ g z I)/2

private theorem complex_realLinear_apply (D : ℂ →L[ℝ] ℂ) (z : ℂ) :
    D z = (z.re:ℂ)*D 1+(z.im:ℂ)*D I := by
  have hz : z = z.re • (1:ℂ)+z.im • I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  nth_rw 1 [hz]
  rw [map_add,map_smul,map_smul]
  rfl

private theorem complex_realLinear_wirtinger (D : ℂ →L[ℝ] ℂ) (u : ℂ) :
    D u+I*D (u*I) = star u*(D 1+I*D I) := by
  have hC : star u=(u.re:ℂ)-(u.im:ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [hC]
  conv_lhs =>
    rw [complex_realLinear_apply D u,complex_realLinear_apply D (u*I)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, Complex.ofReal_neg]
  have hI : I*I=(-1:ℂ) := Complex.I_mul_I
  linear_combination (norm := ring_nf) (u.im:ℂ)*D I*hI

theorem crossoverWirtingerBar_continuous {g : ℂ→ℂ} (hg : ContDiff ℝ 1 g) :
    Continuous (crossoverWirtingerBar g) := by
  have hd := hg.continuous_fderiv one_ne_zero
  unfold crossoverWirtingerBar
  exact ((hd.clm_apply continuous_const).add (continuous_const.mul
    (hd.clm_apply continuous_const))).div_const 2

theorem crossoverWirtingerBar_hasCompactSupport {g : ℂ→ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (crossoverWirtingerBar g) := by
  unfold crossoverWirtingerBar
  have h₁ : HasCompactSupport (fun z ↦ fderiv ℝ g z 1) := hg.fderiv_apply ℝ 1
  have h₂ : HasCompactSupport (fun z ↦ fderiv ℝ g z I) := hg.fderiv_apply ℝ I
  simp only [div_eq_mul_inv]
  exact (h₁.add h₂.mul_left).mul_right

theorem circleMap_origin_eq_mul (r θ : ℝ) :
    circleMap 0 r θ=(r:ℂ)*circleMap 0 1 θ := by
  simp [circleMap_zero]

theorem hasDerivAt_circleMap_zero_radius (θ r : ℝ) :
    HasDerivAt (fun a : ℝ ↦ circleMap 0 a θ) (circleMap 0 1 θ) r := by
  rw [show (fun a : ℝ ↦ circleMap 0 a θ)=(fun a : ℝ ↦ (a:ℂ)*circleMap 0 1 θ) from
    funext (fun a ↦ circleMap_origin_eq_mul a θ)]
  have h := (Complex.ofRealCLM.hasDerivAt (x:=r)).mul_const (circleMap 0 1 θ)
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using h

/-- The normalized linear forms in the polar derivative identity. -/
theorem crossoverWirtingerBar_circleMap_linear (g : ℂ→ℂ) {r : ℝ} (hr : 0<r) (θ : ℝ) :
    let z := circleMap 0 r θ
    let u := circleMap 0 1 θ
    let D := fderiv ℝ g z
    (r:ℂ)*(z⁻¹*crossoverWirtingerBar g z)=(D u+I*D (u*I))/2 := by
  intro z u D
  have hz : z=(r:ℂ)*u := circleMap_origin_eq_mul r θ
  have hu : ‖u‖=1 := by simp [u, norm_circleMap_zero]
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hConj : star u=u⁻¹ := by
    have h : u*star u=1 := by
      change u*(starRingEnd ℂ) u=1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
    calc
      _ = (u*star u)*u⁻¹ := by rw [mul_comm u,mul_assoc,mul_inv_cancel₀ hu₀,mul_one]
      _ = _ := by rw [h,one_mul]
  have hr₀ : (r:ℂ)≠0 := ofReal_ne_zero.mpr hr.ne'
  have he : (r:ℂ)*z⁻¹=u⁻¹ := by
    rw [hz,mul_inv,← mul_assoc,mul_inv_cancel₀ hr₀,one_mul]
  rw [← mul_assoc,he,complex_realLinear_wirtinger D u,hConj]
  unfold crossoverWirtingerBar
  change u⁻¹*((D 1+I*D I)/2)=u⁻¹*(D 1+I*D I)/2
  rw [← mul_div_assoc]

theorem crossoverWirtingerBar_circleMap_polar {g : ℂ→ℂ} (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : 0<r) (θ : ℝ) :
    (r:ℂ)*((circleMap 0 r θ)⁻¹*crossoverWirtingerBar g (circleMap 0 r θ)) =
      (deriv (fun a : ℝ ↦ g (circleMap 0 a θ)) r+
        I/(r:ℂ)*deriv (fun t : ℝ ↦ g (circleMap 0 r t)) θ)/2 := by
  let u := circleMap 0 1 θ
  let z := circleMap 0 r θ
  let D := fderiv ℝ g z
  have hDiff := hg.differentiable (by norm_num) z
  have hRad : deriv (fun a : ℝ ↦ g (circleMap 0 a θ)) r=D u :=
    (hDiff.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_circleMap_zero_radius θ r)).deriv
  have hAng : deriv (fun t : ℝ ↦ g (circleMap 0 r t)) θ=D (z*I) :=
    (hDiff.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ)).deriv
  rw [hRad,hAng]
  have hz : z=(r:ℂ)*u := circleMap_origin_eq_mul r θ
  have hCL : (r:ℂ)≠0 := ofReal_ne_zero.mpr hr.ne'
  have hD : D (z*I)=(r:ℂ)*D (u*I) := by
    rw [hz,mul_assoc]
    change D (r • (u*I))=(r:ℂ)*D (u*I)
    rw [map_smul,Complex.real_smul]
  rw [hD,show I/(r:ℂ)*((r:ℂ)*D (u*I))=I*D (u*I) by
    rw [← mul_assoc,div_mul_cancel₀ _ hCL]]
  exact crossoverWirtingerBar_circleMap_linear g hr θ


private theorem crossover_hasFDerivAt_real_of_hasDerivAt {u : ℂ→ℂ} {z d : ℂ}
    (hu : HasDerivAt u d z) :
    HasFDerivAt u ((d • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  convert hu.hasFDerivAt.restrictScalars ℝ using 1
  ext y
  change d*y=y*d
  exact mul_comm _ _

theorem crossoverWirtingerBar_eq_zero_of_hasDerivAt {u : ℂ→ℂ} {z d : ℂ}
    (hu : HasDerivAt u d z) : crossoverWirtingerBar u z=0 := by
  unfold crossoverWirtingerBar
  rw [(crossover_hasFDerivAt_real_of_hasDerivAt hu).fderiv]
  change (d*1+I*(d*I))/2=0
  rw [mul_one,show I*(d*I)=d*(I*I) by ring,Complex.I_mul_I,mul_neg_one,add_neg_cancel,zero_div]

theorem crossoverWirtingerBar_comp_hasDerivAt {u f : ℂ→ℂ} {z d : ℂ}
    (hu : HasDerivAt u d z) (hf : DifferentiableAt ℝ f (u z)) :
    crossoverWirtingerBar (fun s ↦ f (u s)) z=star d*crossoverWirtingerBar f (u z) := by
  let D := fderiv ℝ f (u z)
  have hd := (hf.hasFDerivAt.comp z (crossover_hasFDerivAt_real_of_hasDerivAt hu)).fderiv
  change fderiv ℝ (fun s ↦ f (u s)) z = _ at hd
  unfold crossoverWirtingerBar
  rw [hd]
  change (D (d*1)+I*D (d*I))/2=star d*((D 1+I*D I)/2)
  rw [mul_one,complex_realLinear_wirtinger, ← mul_div_assoc]

end NHBandPoisson
