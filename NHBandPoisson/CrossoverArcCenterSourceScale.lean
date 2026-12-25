module

public import NHBandPoisson.CrossoverArcCouplingProduct

/-! The center scaling sends the actual two Euler couplings to a
product equal to the bridge time times the squared spectral source. -/

@[expose] public noncomputable section

open Filter
open scoped Topology ComplexConjugate

namespace NHBandPoisson

local notation "PC" => C(unitInterval,ℂ)

def crossoverArcCenterCoupling (a : ℝ) (w : ℂ) : ℂ × ℂ :=
  let c : ℂ := (Real.sqrt a:ℂ)
  (-c*w,-(3/2:ℂ)*c*conj w)

theorem continuous_crossoverArcCenterCoupling (w : ℂ) :
    Continuous (fun a ↦ crossoverArcCenterCoupling a w) := by
  have h := Complex.continuous_ofReal.comp Real.continuous_sqrt
  exact (h.neg.mul_const w).prodMk ((h.const_mul (-(3/2:ℂ))).mul_const (conj w))

theorem crossoverArcCenterCoupling_mul {a : ℝ} (ha : 0≤a) (w : ℂ) :
    (crossoverArcCenterCoupling a w).1*(crossoverArcCenterCoupling a w).2=
      (3*a/2*‖w‖^2:ℝ) := by
  calc
    _ = (3/2:ℂ)*(Real.sqrt a:ℂ)^2*(w*conj w) := by dsimp only [crossoverArcCenterCoupling]; ring
    _ = _ := by
      rw [Complex.mul_conj',← Complex.ofReal_pow,Real.sq_sqrt ha,← Complex.ofReal_pow]
      push_cast
      ring

theorem crossoverArcCenterCoupling_physical {L W : ℝ} (hL : 0<L) (hW : 0<W) (w : ℂ) :
    let ε : ℂ := ((Real.sqrt (L*W))⁻¹:ℝ)
    let δ : ℂ := (1/L:ℝ)
    let t := ε*w
    (-t/δ,-((3/2:ℂ)*conj t)/δ)=crossoverArcCenterCoupling (L/W) w := by
  intro ε δ t
  have hScale : ((Real.sqrt (L*W))⁻¹)/(1/L)=Real.sqrt (L/W) := by
    rw [Real.sqrt_mul hL.le,Real.sqrt_div hL.le]
    field_simp [(Real.sqrt_pos.mpr hL).ne',(Real.sqrt_pos.mpr hW).ne',hL.ne']
    nlinarith [Real.sq_sqrt hL.le]
  have hC : ε/δ=(Real.sqrt (L/W):ℂ) := by
    dsimp only [ε,δ]
    rw [← Complex.ofReal_div,hScale]
  have hConj : conj ε=ε := Complex.conj_ofReal _
  unfold crossoverArcCenterCoupling
  apply Prod.ext
  · change -(ε*w)/δ=-(Real.sqrt (L/W):ℂ)*w
    rw [neg_div,mul_div_right_comm,hC,neg_mul]
  · change -((3/2:ℂ)*conj (ε*w))/δ=-(3/2:ℂ)*(Real.sqrt (L/W):ℂ)*conj w
    rw [map_mul,hConj]
    calc
      _ = -(3/2:ℂ)*(ε/δ)*conj w := by ring
      _ = _ := by rw [hC]

theorem crossoverArcPathResponse_centerCoupling_eq_balanced
    {a : ℝ} (ha : 0<a) {w : ℂ} (hw : w≠0) (d : ℝ) (x : PC×PC) :
    crossoverArcPathResponse (crossoverArcCenterCoupling a w).1 (crossoverArcCenterCoupling a w).2 d x=
      crossoverArcPathResponse ((Real.sqrt (3*a/2):ℂ)*w) ((Real.sqrt (3*a/2):ℂ)*conj w) d x := by
  let b := 3*a/2
  let r := (Real.sqrt b:ℂ)*w
  let s := (Real.sqrt b:ℂ)*conj w
  have hb : 0<b := by dsimp only [b]; positivity
  have h : r*s=(b*‖w‖^2:ℝ) := by
    calc
      _ = (Real.sqrt b:ℂ)^2*(w*conj w) := by dsimp only [r,s]; ring
      _ = _ := by
        rw [Complex.mul_conj',← Complex.ofReal_pow,Real.sq_sqrt hb.le,← Complex.ofReal_pow,Complex.ofReal_mul]
  have hrs : r*s≠0 := by
    rw [h]
    exact_mod_cast (mul_ne_zero hb.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))
  apply crossoverArcPathResponse_eq_of_coupling_product r s _ _ hrs
  rw [crossoverArcCenterCoupling_mul ha.le,h]

end NHBandPoisson
