module

public import NHBandPoisson.GinibreDeterminantTraceBound
public import NHBandPoisson.GinibreWishartTraceMoments
public import NHBandPoisson.GinibreWishartQuadraticMoments

/-! The single-site radial polynomial and its deterministic bounds
depend only on the Wishart input. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

theorem ginibreComplexFrobeniusSq_eq_centered_radial_energy {k : ℕ} (R : Matrix (Fin k) (Fin k) ℂ) :
    ginibreComplexFrobeniusSq R-(k:ℝ) = 2*ginibreWishartCenteredTrace R+ginibreComplexFrobeniusSq (R-1) := by
  have h : (R-1)ᴴ*(R-1)=Rᴴ*R-Rᴴ-R+1 := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one]; noncomm_ring
  simp only [ginibreWishartCenteredTrace,ginibreComplexFrobeniusSq_eq_trace_re,h,Matrix.trace_add,Matrix.trace_sub,
    Matrix.trace_one,Matrix.trace_conjTranspose,Complex.add_re,Complex.sub_re,Complex.star_def,Complex.conj_re,
    Complex.natCast_re,Fintype.card_fin]
  ring

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def crossoverSchurPinRadialPolynomial (R : M) : ℝ := ((2+ginibreComplexFrobeniusSq R)/4)^8

theorem measurable_crossoverSchurPinRadialPolynomial : Measurable crossoverSchurPinRadialPolynomial := by
  unfold crossoverSchurPinRadialPolynomial ginibreComplexFrobeniusSq
  fun_prop

theorem crossoverSchurPinRadialPolynomial_nonneg (R : M) : 0≤crossoverSchurPinRadialPolynomial R :=
  Even.pow_nonneg (by decide : Even 8) _

private theorem pinFrob_le_entry (R : M) : ginibreComplexFrobeniusSq R ≤ 4*‖R‖^2 := by
  calc
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, ‖R‖^2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_entry_le_entrywise_sup_norm R) 2
    _ = _ := by simp; ring

theorem crossoverSchurPinRadialPolynomial_le_power (R : M) :
    crossoverSchurPinRadialPolynomial R ≤ (1+‖R‖)^16 := by
  have he := pinFrob_le_entry R
  calc
    _ ≤ ((1+‖R‖)^2)^8 := pow_le_pow_left₀ (div_nonneg (by linarith [ginibreComplexFrobeniusSq_nonneg R]) (by norm_num))
      (by nlinarith only [he,norm_nonneg R]) 8
    _ = _ := by ring

theorem crossoverSchurPinRadialPolynomial_le_trace_exp (R : M) :
    crossoverSchurPinRadialPolynomial R ≤ Real.exp (2*(ginibreComplexFrobeniusSq R-2)) := by
  let a := (2+ginibreComplexFrobeniusSq R)/4
  have h : a≤Real.exp (a-1) := by simpa only [sub_add_cancel] using Real.add_one_le_exp (a-1)
  have hh := pow_le_pow_left₀ (show 0≤a from div_nonneg (by linarith [ginibreComplexFrobeniusSq_nonneg R]) (by norm_num)) h 8
  rw [← Real.exp_nat_mul] at hh
  refine hh.trans_eq (congrArg Real.exp ?_)
  dsimp only [a]
  push_cast
  ring

theorem crossoverSchurPinRadialPolynomial_on_chart (R : M) (h : ginibreWishartClippedDeviationSq R ≤ 1/4) :
    crossoverSchurPinRadialPolynomial R ≤
      (Real.exp (8*ginibreWishartCenteredTrace R)+Real.exp (16*ginibreWishartClippedDeviationSq R))/2 := by
  let t := ginibreWishartCenteredTrace R
  let s := ginibreWishartClippedDeviationSq R
  have hs : s=‖R-1‖^2 := by
    have he : ‖R-1‖^2≤1 := by
      by_contra! hn
      change min 1 (‖R-1‖^2)≤1/4 at h
      rw [min_eq_left hn.le] at h
      norm_num at h
    exact min_eq_right he
  have ht := ginibreComplexFrobeniusSq_eq_centered_radial_energy R
  norm_num only [Nat.cast_ofNat] at ht
  have hb : ginibreComplexFrobeniusSq (R-1)≤4*s := hs ▸ pinFrob_le_entry (R-1)
  have hh : 2*(ginibreComplexFrobeniusSq R-2)≤4*t+8*s := by dsimp only [t];linarith
  apply (crossoverSchurPinRadialPolynomial_le_trace_exp R).trans ((Real.exp_le_exp.mpr hh).trans _)
  change Real.exp (4*t+8*s) ≤ (Real.exp (8*t)+Real.exp (16*s))/2
  rw [Real.exp_add,show 8*t=4*t+4*t by ring,show 16*s=8*s+8*s by ring,Real.exp_add,Real.exp_add]
  nlinarith [sq_nonneg (Real.exp (4*t)-Real.exp (8*s))]

end NHBandPoisson
