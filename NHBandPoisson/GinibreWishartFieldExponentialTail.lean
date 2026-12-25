module

public import NHBandPoisson.GinibreWishartFieldTail

/-! When the polynomial degree grows at most linearly with the number
of sites, the weighted Wishart tail has an extensive exponential bound. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 2700000 in
theorem exists_lintegral_ginibreWishart_field_outside_tube_degree_le_exp
    (k b : ℕ) {d : ℝ} (hd : 0<d) :
    ∃ σ>0,∃ C>0,∀ (l W p : ℕ), k+1≤W → 4*p≤W → p≤b*(l+1) →
      let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
      (∫⁻ R in (ginibreScalarWishartTube (k:=k) (l:=l) d)ᶜ,
        ENNReal.ofReal ((1+‖R‖)^p) ∂μ)≤
        ENNReal.ofReal (2*(k+1:ℝ)*Real.exp (C*(l+1:ℝ)-σ*(W:ℝ))) := by
  let ε := min (1/2:ℝ) (d/(4*(k+1:ℝ)))
  have hε : 0<ε := lt_min (by norm_num) (div_pos hd (by positivity))
  have hε₁ : ε<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεδ : 4*(k+1:ℝ)*ε≤d := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0<4*(k+1:ℝ) by positivity)).mp (min_le_right _ _)
  let c := ginibreWishartTwoSidedRate ε
  let C := 1+2*(k+1:ℝ)*(b:ℝ)
  have hc : 0<c := ginibreWishartTwoSidedRate_pos hε hε₁
  refine ⟨c/2,half_pos hc,C,by unfold C; positivity,?_⟩
  intro l W p hW hp hDegree μ
  let L := (l+1:ℝ)
  let K := (k+1:ℝ)
  let x := 4*K*(p:ℝ)
  let y := -c*(W:ℝ)
  have hL : 0<L := by unfold L; positivity
  have hK : 0<K := by unfold K; positivity
  have hCast : (((l+1:ℕ):ℝ≥0∞))=ENNReal.ofReal L := by
    unfold L
    rw [← Nat.cast_succ,ENNReal.ofReal_natCast]
  have hDegree' : (p:ℝ)≤(b:ℝ)*L := by unfold L; exact_mod_cast hDegree
  have hRaw := lintegral_ginibreWishart_field_outside_tube_pow_le (l:=l) W hW p hp hε hε₁ hεδ
  refine hRaw.trans ?_
  dsimp only at *
  change ((↑(l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp x))^(1/2:ℝ)*
    ((↑(l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (4*K^2*Real.exp y))^(1/2:ℝ)≤_
  rw [hCast,← ENNReal.ofReal_mul hL.le,← ENNReal.ofReal_mul hL.le,
    ENNReal.ofReal_rpow_of_pos (show 0<L*Real.exp x by positivity),
    ENNReal.ofReal_rpow_of_pos (show 0<L*(4*K^2*Real.exp y) by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_mul hL.le,Real.sqrt_mul hL.le,
    Real.sqrt_mul (show 0≤4*K^2 by positivity),
    show 4*K^2=(2*K)^2 by ring,Real.sqrt_sq (by positivity),
    ← Real.exp_half,← Real.exp_half]
  have hSimpl :
      Real.sqrt L*Real.exp (x/2)*(Real.sqrt L*(2*K*Real.exp (y/2)))=
        2*K*(L*Real.exp (x/2+y/2)) := by
    rw [Real.exp_add]
    calc
      _ = 2*K*(Real.sqrt L*Real.sqrt L*(Real.exp (x/2)*Real.exp (y/2))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hL.le]
  rw [hSimpl]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hLE : L≤Real.exp L := by linarith only [Real.add_one_le_exp L]
  refine (mul_le_mul_of_nonneg_right hLE (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hDegree' (show 0≤2*K by positivity)
  change L+(x/2+y/2)≤C*L-c/2*(W:ℝ)
  unfold x y C K at *
  nlinarith only [h]

end NHBandPoisson
