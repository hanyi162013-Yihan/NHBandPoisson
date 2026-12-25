module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A square-root increment modulus lets a slope limit on all
reciprocal integer spacings pass to arbitrary positive spacings. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem reciprocal_natFloor_inv_bounds {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    let n := ⌊x⁻¹⌋₊
    let y := ((n:ℕ):ℝ)⁻¹
    x ≤ y ∧ y ≤ 2*x ∧ y-x ≤ 2*x^2 := by
  intro n y
  have hU : 2 ≤ x⁻¹ := by
    rw [← one_div,le_div_iff₀ hx]
    linarith
  have hLo : (n:ℝ) ≤ x⁻¹ := Nat.floor_le (inv_nonneg.mpr hx.le)
  have hHi : x⁻¹ < (n:ℝ)+1 := Nat.lt_floor_add_one (x⁻¹)
  have hN : 0 < (n:ℝ) := by linarith only [hU,hHi]
  have h₁ : x ≤ y := by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hx) hN).mpr hLo
  have h₂ : y ≤ 2*x := by
    have h : x⁻¹/2 ≤ (n:ℝ) := by linarith only [hU,hHi]
    refine ((inv_le_inv₀ hN (by positivity : 0 < x⁻¹/2)).mpr h).trans_eq ?_
    rw [inv_div,div_inv_eq_mul]
  refine ⟨h₁,h₂,?_⟩
  have hDiff : y-x = y*x*(x⁻¹-(n:ℝ)) := by
    dsimp [y]
    field_simp [hx.ne',hN.ne']
  calc
    _ = y*x*(x⁻¹-(n:ℝ)) := hDiff
    _ ≤ y*x := mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hN.le) hx.le) (by linarith only [hHi])
    _ ≤ 2*x^2 := by nlinarith only [mul_le_mul_of_nonneg_right h₂ hx.le]

theorem tendsto_slope_nhdsGT_of_reciprocal_grid
    (F : ℝ → ℝ) {M c : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x ∧ F x ≤ M*x)
    (hModulus : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      |F x-F y| ≤ 2*M*Real.sqrt (y-x)*Real.sqrt y)
    (hRecip : Tendsto (fun n : ℕ ↦ F ((n:ℝ)⁻¹)/(n:ℝ)⁻¹) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ F x/x) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  let N (x : ℝ) := ⌊x⁻¹⌋₊
  let y (x : ℝ) := ((N x:ℕ):ℝ)⁻¹
  have hNT : Tendsto N (𝓝[>] (0:ℝ)) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have hT : Tendsto (fun x : ℝ ↦ F (y x)/y x) (𝓝[>] (0:ℝ)) (𝓝 c) :=
    hRecip.comp hNT
  have hSmall : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x ∧ x ≤ 1/2 := by
    filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0<x from self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with x hx h'
    exact ⟨hx,h'.le⟩
  have hError : Tendsto (fun x : ℝ ↦ F x/x-F (y x)/y x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    let G (x : ℝ) := 4*M*Real.sqrt x+2*M*x
    have hG : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hg : Continuous G := (Real.continuous_sqrt.const_mul _).add (continuous_id.const_mul _)
      simpa only [G,Real.sqrt_zero,mul_zero,add_zero] using hg.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hG
    filter_upwards [hSmall] with x hx
    obtain ⟨hxy,hy₂,hGap⟩ := reciprocal_natFloor_inv_bounds hx.1 hx.2
    change x ≤ y x at hxy
    change y x ≤ 2*x at hy₂
    change y x-x ≤ 2*x^2 at hGap
    have hy : 0 < y x := hx.1.trans_le hxy
    have hOne : y x ≤ 1 := by linarith only [hy₂,hx.2]
    have hE := hBound (y x) ⟨hy.le,hOne⟩
    have hMod := hModulus x (y x) hx.1.le hxy hOne
    have hS₁ : Real.sqrt (y x-x) ≤ Real.sqrt 2*x := by
      refine (Real.sqrt_le_sqrt hGap).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq hx.1.le]
    have hS₂ : Real.sqrt (y x) ≤ Real.sqrt 2*Real.sqrt x :=
      (Real.sqrt_le_sqrt hy₂).trans_eq (Real.sqrt_mul (by norm_num) x)
    have hProd : Real.sqrt (y x-x)*Real.sqrt (y x) ≤ 2*x*Real.sqrt x := by
      refine (mul_le_mul hS₁ hS₂ (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hx.1.le)).trans_eq ?_
      rw [show Real.sqrt 2 * x * (Real.sqrt 2 * Real.sqrt x) =
        (Real.sqrt 2)^2*x*Real.sqrt x by ring,Real.sq_sqrt (by norm_num)]
    have he : F x/x-F (y x)/y x =
        (F x-F (y x))/x+(F (y x)/y x)*((y x-x)/x) := by
      field_simp [hx.1.ne',hy.ne']
      ring
    rw [Real.dist_eq,sub_zero,he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hx.1,abs_of_nonneg (by positivity [hE.1, hx.1,hy,sub_nonneg.mpr hxy] :
      0 ≤ (F (y x)/y x)*((y x-x)/x))]
    have hA : |F x-F (y x)|/x ≤ 4*M*Real.sqrt x := by
      apply (div_le_iff₀ hx.1).mpr
      calc
        _ ≤ 2*M*(Real.sqrt (y x-x)*Real.sqrt (y x)) := by simpa only [mul_assoc] using hMod
        _ ≤ 2*M*(2*x*Real.sqrt x) := mul_le_mul_of_nonneg_left hProd (by positivity)
        _ = _ := by ring
    have hB : (F (y x)/y x)*((y x-x)/x) ≤ 2*M*x := by
      have h' : F (y x)/y x ≤ M := (div_le_iff₀ hy).mpr hE.2
      have hD : (y x-x)/x ≤ 2*x := (div_le_iff₀ hx.1).mpr (hGap.trans_eq (by ring))
      exact (mul_le_mul h' hD (div_nonneg (sub_nonneg.mpr hxy) hx.1.le) hM).trans_eq (by ring)
    exact add_le_add hA hB
  simpa only [sub_add_cancel,zero_add] using hError.add hT

end NHBandPoisson
