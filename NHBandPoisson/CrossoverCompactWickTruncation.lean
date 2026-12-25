module

public import NHBandPoisson.CrossoverCompactWickChannelReadout
public import NHBandPoisson.CrossoverScalarCubicCLT

/-! The full compact Gaussian Wick score admits fixed-lag
approximations in mean square uniformly over compact bulk intervals. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "μ[" L "]" => Measure.pi (fun _ : Fin L×I ↦ gaussianReal 0 1)

def crossoverCompactWickScore {L : ℕ} (H : I→M) (w : ℕ→ℝ) (m : ℕ) (x : Fin L×I→ℝ) : ℝ :=
  crossoverNormalizedChannelWickSumOn (crossoverCompactWickTerms I (Finset.range m))
    crossoverCompactWickLag crossoverCompactWickLabel (crossoverCompactWickCoefficient H w) Finset.univ x

theorem memLp_crossoverCompactWickScore {L : ℕ} (H : I→M) (w : ℕ→ℝ) (m : ℕ) :
    MemLp (crossoverCompactWickScore (L := L) H w m) 2 μ[L] :=
  memLp_crossoverNormalizedChannelWickSumOn _ _ _ _ _

private theorem crossoverCompactWickTerms_range_sdiff (n m : ℕ) :
    crossoverCompactWickTerms I (Finset.range n) \ crossoverCompactWickTerms I (Finset.range m) =
      Finset.univ ×ˢ crossoverDiscardedWickLags n m := by
  classical
  ext b
  simp only [crossoverCompactWickTerms,crossoverDiscardedWickLags,Finset.mem_sdiff,Finset.mem_product,
    Finset.mem_univ,true_and,Finset.mem_range,Finset.mem_filter]
  omega

private theorem crossoverCompactWickTerms_range_mono {n m : ℕ} (h : m≤n) :
    crossoverCompactWickTerms I (Finset.range m) ⊆ crossoverCompactWickTerms I (Finset.range n) :=
  Finset.product_subset_product (fun _ h ↦ h)
    (Finset.product_subset_product (Finset.range_mono h)
      (Finset.product_subset_product (Finset.range_mono h) (Finset.range_mono h)))

set_option maxHeartbeats 5100000 in
theorem exists_integral_sq_crossoverCompactWickScore_truncate_le (H : I→M) {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C≥0,∀ {q : ℝ},0≤q → q≤1-δ → ∀ {L m : ℕ},0<L → m≤L →
      let w := crossoverScalarARWeight q L
      (∫ x : Fin L×I→ℝ,(crossoverCompactWickScore H w L x-crossoverCompactWickScore H w m x)^2
        ∂μ[L])≤C*(1-δ/2)^(2*m) := by
  classical
  let D := 12/δ^2
  let a := 1-δ/2
  let M₀ := ∑ b : Fin 2 × (I × (I × I)), |crossoverCompactWickMatrixCoefficient H b|
  have hD : 0≤D := by unfold D; positivity
  have hM₀ : 0≤M₀ := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  refine ⟨162*M₀^2*D^6,by positivity,?_⟩
  intro q hq hBulk L m hL hm w
  let B := crossoverCompactWickTerms I (Finset.range L) \ crossoverCompactWickTerms I (Finset.range m)
  let c := crossoverCompactWickCoefficient H w
  have hPoint (x : Fin L×I→ℝ) :
      crossoverCompactWickScore H w L x-crossoverCompactWickScore H w m x =
        crossoverNormalizedChannelWickSumOn B crossoverCompactWickLag crossoverCompactWickLabel c
          Finset.univ x := by
    unfold crossoverCompactWickScore crossoverNormalizedChannelWickSumOn
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sdiff (crossoverCompactWickTerms_range_mono hm)]
    dsimp only [B,c]
    ring
  have hFull : (∑ j∈Finset.range L,|w j|)≤D := by
    simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
      sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk hL (Nat.zero_le L)
  have hTail : (∑ j∈Finset.Ico m L,|w j|)≤D*a^m :=
    sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk hL hm
  have hLag : (∑ j∈crossoverDiscardedWickLags L m,|w j.1*w j.2.1*w j.2.2|) ≤ 3*D^3*a^m := by
    refine (sum_abs_crossoverDiscardedWickLags_le w L m).trans ?_
    calc
      _ ≤ 3*D^2*(D*a^m) := by gcongr
      _ = _ := by ring
  have hCoef : (∑ b∈B,|c b|)≤M₀*(3*D^3*a^m) := by
    unfold B c
    rw [crossoverCompactWickTerms_range_sdiff,Finset.sum_product]
    simp only [crossoverCompactWickCoefficient,abs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_mul] using hLag) hM₀
  simp_rw [hPoint]
  have hBound := integral_sq_crossoverNormalizedChannelWickSumOn_le (L := L) B
    crossoverCompactWickLag crossoverCompactWickLabel c Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,div_self (Nat.cast_ne_zero.mpr hL.ne'),mul_one] at hBound
  refine hBound.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun b _ ↦ abs_nonneg (c b))) hCoef 2) (by norm_num)).trans_eq ?_)
  rw [show (1-δ/2)^(2*m)=(a^m)^2 by rw [← pow_mul,Nat.mul_comm]]
  ring

end NHBandPoisson
