module

public import NHBandPoisson.PoissonDirectionOpenEigenLaw
public import NHBandPoisson.ColumnDensityScales

/-! Logarithmic score scale for the pointwise open right eigenline.
The cofactor comparison costs at most 8W(n+1), so taking the deviation
parameter to be (K+6) log(2W) pays for this and the union over all
bonds when n+1 ≤ W². -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W n : ℕ} {z : ℂ}

theorem openRightEigen_score_rate (hW : 16≤W) (hn : n+1≤W^2) (K : ℕ) :
    (n+1:ℕ)*ENNReal.ofReal (8*W)*(n*ENNReal.ofReal
      (2*Real.exp (-(((K+6:ℕ):ℝ)*Real.log (2*W))))) ≤ ENNReal.ofReal (1/(W:ℝ)^K) := by
  have hp : (0:ℝ)<W := by exact_mod_cast (show 0<W by omega)
  have hw : (16:ℝ)≤W := by exact_mod_cast hW
  have h₁ : ((n+1:ℕ):ℝ)≤(W:ℝ)^2 := by exact_mod_cast hn
  have h₂ : (n:ℝ)≤(W:ℝ)^2 := (Nat.cast_le.mpr (Nat.le_succ n)).trans h₁
  rw [← ENNReal.ofReal_natCast (n+1),← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : ((2*(W:ℝ))^(K+6))⁻¹≤((W:ℝ)^(K+6))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le (by linarith) _)
  calc
    _ ≤ (W:ℝ)^2*(8*W)*(W^2*(2*((W:ℝ)^(K+6))⁻¹)) := by gcongr
    _ = (16/(W:ℝ))*(1/(W:ℝ)^K) := by rw [pow_add]; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hp).mpr hw)

theorem openRightEigen_score_scale (hW : 1≤W) (hl : 1≤Real.log (2*(W:ℝ))) (K : ℕ) :
    18/(W:ℝ)+Real.sqrt (44*(((K+6:ℕ):ℝ)*Real.log (2*W))/W) ≤
      (18+Real.sqrt (44*(K+6:ℕ)))*columnEta W := by
  rw [add_mul,div_eq_mul_inv (18:ℝ)]
  refine add_le_add (mul_le_mul_of_nonneg_left (columnInv_le_eta hW hl) (by norm_num)) ?_
  unfold columnEta
  rw [← Real.sqrt_mul (by positivity),← mul_div_assoc (44*_ : ℝ),mul_assoc]

/-- Simultaneous bound on the physical edge scores under the ordinary
pointwise counting law. No marks or deleted rows are used. -/
theorem openRightPointwiseEigenline_score_regularity
    (hW : 16≤W) (hl : 1≤Real.log (2*(W:ℝ))) {k : ℕ} (hk : W=k+1)
    (hn : n+1≤W^2) (hz : ‖z‖≤1) (K : ℕ) :
    openRightPointwiseEigenlineKernel k n z {P | ∃ e,
      (18+Real.sqrt (44*(K+6:ℕ)))*columnEta W <
      |openPathEdgeScore (fun _ ↦ ‖z‖^2) (pathLogMassIncrements (markedBlockMass P)) e|} ≤
      ENNReal.ofReal (1/(W:ℝ)^K) := by
  let u := ((K+6:ℕ):ℝ)*Real.log (2*W)
  have hu : 0≤u := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hl)
  have hs := openRightEigen_score_scale (show 1≤W by omega) hl K
  subst W
  refine (measure_mono ?_).trans ((openRightPointwiseEigenline_score_tail k n hz hu).trans
    (openRightEigen_score_rate hW hn K))
  rintro P ⟨e,he⟩
  exact ⟨e,hs.trans_lt he⟩

end NHBandPoisson
