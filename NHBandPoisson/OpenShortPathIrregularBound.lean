module

public import NHBandPoisson.OpenIrregularSecondMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! On polynomial-length paths the exponential profile tail absorbs
the deterministic dimension factors in the inverse mark. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem finiteOpenDensity_le_traceScale {W L : ℕ} (hW : 0<W) (hL : 0<L) (z : ℂ) :
    finiteOpenDensity W L z≤ENNReal.ofReal (3*(W:ℝ)^2*L/Real.pi) := by
  let N := W*L
  let σ := traceShiftVariance W L
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.mul_pos hW hL
  have h := gaussianSpectrumDensity_le (centeredOpenLaw W L) (traceShiftVariance_pos hW hL) z
  rw [card_site] at h
  unfold finiteOpenDensity
  refine (mul_le_mul_of_nonneg_left h zero_le).trans_eq ?_
  have hρ : circularGaussianDensityReal σ 0=3*(W:ℝ)^2*L/Real.pi := by
    unfold σ circularGaussianDensityReal
    rw [traceShiftVariance_eq hW hL]
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,mul_one,
      NNReal.coe_div,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,Nat.cast_mul]
    have hw : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
    have hl : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
    field_simp [Real.pi_ne_zero,hw,hl]
    ring
  rw [← hρ]
  change ((N:ℕ):ℝ≥0∞)⁻¹*ENNReal.ofReal ((N:ℝ)*circularGaussianDensityReal σ 0)=_
  rw [ENNReal.ofReal_mul hN.le,ENNReal.ofReal_natCast,← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.mul_pos hW hL).ne') (ENNReal.natCast_ne_top _),one_mul]

set_option maxHeartbeats 2000000 in
theorem exists_openShortPathIrregularBound {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ R W₀ : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ k n, R≤n+1 → W₀≤k+1 → n+1≤(k+1)^144 →
      ∀ᵐ z : ℂ ∂volume, z∈bulk δ → openIrregularSecondMoment k n c z≤ENNReal.ofReal C := by
  obtain ⟨d,c,η,V,hc,hη,_,hTail⟩ := exists_openRightActual_irregularTail_le hδ hδ'
  have hExp : Tendsto (fun w : ℕ ↦ (w:ℝ)^580*Real.exp (-η*(w:ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (580:ℕ) η hη).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,Real.rpow_natCast] using h
  obtain ⟨W₁,hW₁⟩ := eventually_atTop.mp (hExp.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  let W₀ := max W₁ ⌈V⌉₊
  let C : ℝ := 144/Real.pi
  have hC : 0<C := by unfold C; positivity
  refine ⟨2*d+3,W₀,c,C,hc,hC,?_⟩
  intro k n hr hw hshort
  let w : ℕ := k+1
  let l : ℕ := n+1
  let T : ℝ≥0∞ := ((l:ℕ):ℝ≥0∞)*ENNReal.ofReal (8*(w:ℝ))*
    ((n:ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-η*(w:ℝ))))
  have hw₁ : 0<w := Nat.succ_pos _
  have hl₁ : 0<l := Nat.succ_pos _
  have hV : V≤(w:ℝ) := (Nat.le_ceil V).trans (by exact_mod_cast (le_max_right W₁ ⌈V⌉₊).trans hw)
  have hAE := ae_openIrregularSecondMoment_le (k:=k) (n:=n) (c:=c) (T:=T)
    (hTail k n (by omega) hV)
  filter_upwards [hAE] with z hz hz'
  refine (hz hz').trans ((mul_le_mul_of_nonneg_left (finiteOpenDensity_le_traceScale hw₁ hl₁ z) zero_le).trans ?_)
  have hNat (x : ℕ) : ENNReal.ofReal (x:ℝ)=(x:ℝ≥0∞) := ENNReal.ofReal_natCast x
  have he (x : ℝ) : 0≤Real.exp (-η*x) := Real.exp_nonneg _
  change ENNReal.ofReal (3*(w:ℝ)*l)*T*ENNReal.ofReal (3*(w:ℝ)^2*l/Real.pi)≤_
  unfold T
  rw [← hNat l,← hNat n]
  repeat' rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hwℝ : 0≤(w:ℝ) := by positivity
  have hlPow : (l:ℝ)≤(w:ℝ)^144 := by exact_mod_cast hshort
  have hnPow : (n:ℝ)≤(w:ℝ)^144 :=
    (show (n:ℝ)≤(l:ℝ) by exact_mod_cast Nat.le_succ n).trans hlPow
  have hMain : (w:ℝ)^4*(l:ℝ)^3*n≤(w:ℝ)^580 := calc
    _≤(w:ℝ)^4*((w:ℝ)^144)^3*(w:ℝ)^144 := by
      gcongr
    _=_ := by ring
  have hExp' : (w:ℝ)^580*Real.exp (-η*(w:ℝ))≤1 := (hW₁ w ((le_max_left _ _).trans hw)).le
  change _≤C
  calc
    _=C*((w:ℝ)^4*(l:ℝ)^3*n*Real.exp (-η*(w:ℝ))) := by unfold C; ring
    _≤C*((w:ℝ)^580*Real.exp (-η*(w:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMain (he _)) hC.le
    _≤C := mul_le_of_le_one_right hC.le hExp'

end NHBandPoisson
