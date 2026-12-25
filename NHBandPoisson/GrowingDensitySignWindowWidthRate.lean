module

public import NHBandPoisson.GrowingDensityFiniteSignWindowPerron
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Logarithmic padding absorbs the geometric Perron error, and the
product perturbation over that padding has the required width rate. -/

@[expose] public noncomputable section

open Set Filter Asymptotics
open scoped BigOperators Topology

namespace NHBandPoisson

def growingDensitySignWindowPadding (a : ℝ) (W : ℕ) : ℕ :=
  Nat.ceil (a*Real.log (2*(W:ℝ)))

private theorem exists_growingDensitySignWindowPadding (ρ : ℝ) (hρ : ρ∈Ico (0:ℝ) 1) :
    ∃ a>0, ∀ W : ℕ, 1≤W →
      ρ^(growingDensitySignWindowPadding a W)≤(W:ℝ)^(-(1:ℝ)/20) := by
  let θ := max ρ (1/2)
  have hθ : 0<θ := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_right _ _)
  have hθ₁ : θ<1 := max_lt hρ.2 (by norm_num)
  have hL : Real.log θ<0 := Real.log_neg hθ hθ₁
  let a := (1/20)/(-Real.log θ)
  have ha : 0<a := div_pos (by norm_num) (neg_pos.mpr hL)
  refine ⟨a,ha,fun W hW ↦ ?_⟩
  let w : ℝ := W
  let k := growingDensitySignWindowPadding a W
  have hw : 0<w := by unfold w; exact_mod_cast (zero_lt_one.trans_le hW)
  have hK : a*Real.log (2*w)≤(k:ℝ) := Nat.le_ceil _
  have hLog : Real.log w≤Real.log (2*w) := Real.log_le_log hw (by linarith)
  have hId : a*Real.log (2*w)*Real.log θ=(-(1:ℝ)/20)*Real.log (2*w) := by
    unfold a
    field_simp [hL.ne]
  calc
    _ ≤ θ^k := pow_le_pow_left₀ hρ.1 (le_max_left _ _) _
    _ = Real.exp ((k:ℝ)*Real.log θ) := by rw [Real.exp_nat_mul,Real.exp_log hθ]
    _ ≤ Real.exp (a*Real.log (2*w)*Real.log θ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hK hL.le)
    _ = Real.exp ((-(1:ℝ)/20)*Real.log (2*w)) := by rw [hId]
    _ ≤ Real.exp ((-(1:ℝ)/20)*Real.log w) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hLog (by norm_num))
    _ = _ := by rw [Real.rpow_def_of_pos hw,mul_comm]

private theorem eventually_growingDensitySignWindow_product_error (a C : ℝ)
    (ha : 0<a) (hC : 0≤C) :
    ∀ᶠ W : ℕ in atTop,
      ((growingDensitySignWindowPadding a W+(growingDensitySignWindowPadding a W+1):ℕ):ℝ)*
        (C*(W:ℝ)^(-(1:ℝ)/20)) ≤ (W:ℝ)^(-(1:ℝ)/40) := by
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLittle := ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/40 by norm_num)).const_mul_left
    (C*(4*a+3))).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [hCast.eventually hLittle,hCast.eventually_ge_atTop (2:ℝ),
    (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1] with W hLittle hW hLog
  let w : ℝ := W
  let k := growingDensitySignWindowPadding a W
  have hw : 0<w := by linarith
  change 1≤Real.log w at hLog
  have hLn : 0≤Real.log w := zero_le_one.trans hLog
  have hNorm : C*(4*a+3)*Real.log w≤w^((1:ℝ)/40) := by
    change ‖C*(4*a+3)*Real.log w‖≤1*‖w^((1:ℝ)/40)‖ at hLittle
    rwa [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at hLittle
  have h₂ : Real.log 2≤Real.log w := Real.log_le_log (by norm_num) hW
  have hDouble : Real.log (2*w)≤2*Real.log w := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hw.ne']
    linarith only [h₂]
  have hK : (k:ℝ)≤a*Real.log (2*w)+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg ha.le (Real.log_nonneg (by linarith)))).le
  have hCap : ((k+(k+1):ℕ):ℝ)≤(4*a+3)*Real.log w := by
    push_cast
    nlinarith only [hK,mul_le_mul_of_nonneg_left hDouble ha.le,hLog]
  change ((k+(k+1):ℕ):ℝ)*(C*w^(-(1:ℝ)/20))≤w^(-(1:ℝ)/40)
  calc
    _ ≤ ((4*a+3)*Real.log w)*(C*w^(-(1:ℝ)/20)) :=
      mul_le_mul_of_nonneg_right hCap (by positivity)
    _ = (C*(4*a+3)*Real.log w)*w^(-(1:ℝ)/20) := by ring
    _ ≤ w^((1:ℝ)/40)*w^(-(1:ℝ)/20) := mul_le_mul_of_nonneg_right hNorm (by positivity)
    _ = _ := by rw [← Real.rpow_add hw]; norm_num

theorem exists_growingDensity_actualSignWindow_widthRate {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1) :
    ∃ a>0, ∀ C≥0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ L R : Fin 2 → ℝ,
      (∀ i,0≤L i) → (∀ j,0≤R j) → (∃ i,0<L i) → (∃ j,0<R j) →
      ∀ A : Fin (k+(k+1)) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ b i j, |A b i j-kernelReferenceTransfer q i j|≤C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q i j) →
      ∀ (f : Fin 2 → Fin 2 → ℝ) (B : ℝ), (∀ i j, |f i j|≤B) →
      (0<∑ u,growingDensityTransferSignWeight L R A u) ∧
      |growingDensitySignWindowExpectation L R A f-growingDensityPerronPairExpectation q f| ≤
        20*B*(W:ℝ)^(-(1:ℝ)/40) := by
  obtain ⟨ρ,hρ,hWindow⟩ := exists_growingDensity_actualSignWindow_geometric hQ₀ hQ₁
  obtain ⟨a,ha,hPadding⟩ := exists_growingDensitySignWindowPadding ρ hρ
  refine ⟨a,ha,fun C hC ↦ ?_⟩
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/40 by norm_num)).comp hCast).eventually_le_const
    (show (0:ℝ)<1/12 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),hSmall,eventually_growingDensitySignWindow_product_error a C ha hC]
    with W hW hSmall hProduct
  intro k q hq L R hL hR hLp hRp A hA f B hB
  let w : ℝ := W
  let p := w^(-(1:ℝ)/40)
  let ε := C*w^(-(1:ℝ)/20)
  let t := ((k+(k+1):ℕ):ℝ)*ε
  let d := Real.exp t-1
  let e := ρ^k+ρ^k+ρ^k*ρ^k
  have hw : 0<w := by unfold w; exact_mod_cast (zero_lt_one.trans_le hW)
  have hp₀ : 0≤p := by unfold p; positivity
  have hp : p≤1/12 := by simpa only [Function.comp_apply,p,w,neg_div] using hSmall
  have hB₀ : 0≤B := (abs_nonneg (f 0 0)).trans (hB 0 0)
  have hε₀ : 0≤ε := by unfold ε; positivity
  have ht₀ : 0≤t := by unfold t; positivity
  have ht : t≤p := hProduct
  have hK : (1:ℝ)≤((k+(k+1):ℕ):ℝ) := by exact_mod_cast (show 1≤k+(k+1) by omega)
  have hε₁ : ε≤1 := by
    have hεt : ε≤t := le_mul_of_one_le_left hε₀ hK
    linarith only [hεt,ht,hp]
  have hd₀ : 0≤d := sub_nonneg.mpr (Real.one_le_exp ht₀)
  have hd : d≤2*p := by
    have h := Real.abs_exp_sub_one_le (show |t|≤1 by rw [abs_of_nonneg ht₀]; linarith only [ht,hp])
    rw [abs_of_nonneg ht₀] at h
    exact ((le_abs_self d).trans h).trans (by linarith only [ht])
  have hρk : 0≤ρ^k := pow_nonneg hρ.1 _
  have hρp : ρ^k≤p := (hPadding W hW).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hW) (by norm_num))
  have hρ₁ : ρ^k≤1 := pow_le_one₀ hρ.1 hρ.2.le
  have he₀ : 0≤e := by unfold e; positivity
  have he : e≤3*p := by
    have h := mul_le_of_le_one_right hρk hρ₁
    unfold e
    linarith only [h,hρp]
  have hd₁ : d<1 := by linarith only [hd,hp]
  have he₁ : e<1 := by linarith only [he,hp]
  have h := hWindow q hq k k L R hL hR hLp hRp A ε hε₀ hε₁ hA f B hB hd₁ he₁
  refine ⟨h.1,h.2.trans ?_⟩
  have hD : 2*B*d/(1-d)≤4*B*d := by
    have h := div_le_div_of_nonneg_left (by positivity : 0≤2*B*d)
      (by norm_num : (0:ℝ)<1/2) (show 1/2≤1-d by linarith only [hd,hp])
    exact h.trans_eq (by ring)
  have hE : 2*B*e/(1-e)≤4*B*e := by
    have h := div_le_div_of_nonneg_left (by positivity : 0≤2*B*e)
      (by norm_num : (0:ℝ)<1/2) (show 1/2≤1-e by linarith only [he,hp])
    exact h.trans_eq (by ring)
  change 2*B*d/(1-d)+2*B*e/(1-e)≤20*B*p
  nlinarith only [hD,hE,mul_le_mul_of_nonneg_left hd hB₀,mul_le_mul_of_nonneg_left he hB₀]

end NHBandPoisson
