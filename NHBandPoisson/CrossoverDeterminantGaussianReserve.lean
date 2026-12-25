module

public import NHBandPoisson.GinibreRangeProjectionDeterminant

/-! The incoming finite-rank correction consumes an arbitrarily small
quadratic coefficient. The coefficient from the main Frobenius energy
is kept explicit. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem norm_det_ginibreLowRank_le_gaussian_reserve
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (T B : Matrix I I ℂ) {r : ℕ}
    {t₀ t₁ b₀ b₁ y C ε : ℝ} (hC : 1≤C) (hε : 0<ε)
    (hTrace : T.trace.re≤t₀+t₁*y)
    (hFrob : ginibreComplexFrobeniusSq T≤b₀+b₁*y^2)
    (hRank : B.rank≤r) (hNorm : ‖B‖≤C*y) :
    ‖((1:Matrix I I ℂ)+T+B).det‖ ≤ Real.exp
      (t₀+2*b₀+(r:ℝ)*(7+Real.log C)+(t₁+r)^2/(4*ε)+(2*b₁+ε)*y^2) := by
  have hC₀ : 0<C := zero_lt_one.trans_le hC
  have h1 : (1:ℝ)≤1+‖B‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hY : 1+‖B‖≤C*Real.exp y := by
    calc
      _ ≤ C*(1+y) := by nlinarith only [hNorm,hC]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp y) hC₀.le
  have hPow : (1+‖B‖)^B.rank≤Real.exp ((r:ℝ)*(Real.log C+y)) := by
    apply ((pow_le_pow_right₀ h1 hRank).trans (pow_le_pow_left₀ (zero_le_one.trans h1) hY r)).trans_eq
    conv_lhs => rw [← Real.exp_log hC₀,← Real.exp_add,← Real.exp_nat_mul]
  have hR : (B.rank:ℝ)≤r := by exact_mod_cast hRank
  have hSq : (t₁+r)*y≤(t₁+r)^2/(4*ε)+ε*y^2 := by
    have h : ((t₁+r)*y-ε*y^2)*(4*ε)≤(t₁+r)^2 := by
      nlinarith only [sq_nonneg (2*ε*y-(t₁+r))]
    have h' := (le_div_iff₀ (show 0<4*ε by positivity)).mpr h
    linarith only [h']
  apply (norm_det_ginibreLowRank T B).trans
  calc
    _ ≤ Real.exp ((r:ℝ)*(Real.log C+y))*
        Real.exp (t₀+t₁*y+2*(b₀+b₁*y^2)+7*(r:ℝ)) :=
      mul_le_mul hPow (Real.exp_le_exp.mpr (by linarith only [hTrace,hFrob,hR]))
        (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hSq]

/-- The number of deterministic cuts can be chosen before the dimension.
A main energy bound proportional to the reciprocal cut count and an
incoming rank proportional to the count permit any fixed Gaussian
quadratic coefficient. -/
theorem exists_norm_det_ginibreLowRank_refined_reserve
    {S H B θ t₀ h₀ : ℝ} (hH : 0 ≤ H) (hB : 1 ≤ B) (hθ : 0 < θ)
    (ht₀ : 0 ≤ t₀) (hh₀ : 0 ≤ h₀) (r : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I],
      ∀ (D P Q : Matrix I I ℂ) (j : ℕ) {κ : ℝ}, 0 ≤ κ →
      D.trace.re ≤ t₀ → ginibreComplexFrobeniusSq D ≤ h₀ →
      ‖P.trace‖ ≤ S*κ → ginibreComplexFrobeniusSq P ≤ (H/b)*κ^2 →
      Q.rank ≤ r*b*j → ‖Q‖ ≤ B^j*κ →
      ∀ ω : ℂ,
      ‖((1:Matrix I I ℂ)+D+ω • (P+Q)).det‖ ≤
        Real.exp (K*(1+(j:ℝ)^2)+θ*(‖ω‖*κ)^2) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (8*H/θ)
  have hb₀ : 0 < b := by exact_mod_cast (show 0 < (b:ℝ) from (by positivity : 0 ≤ 8*H/θ).trans_lt hb)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb₀
  let r₀ := r*b
  let ε := θ/2
  let K := t₀+4*h₀+(r₀:ℝ)*(7+Real.log B)+(S^2+(r₀:ℝ)^2)/θ
  have hK : 0 ≤ K := by
    have h := Real.log_nonneg hB
    dsimp only [K]
    positivity
  refine ⟨b,hb₀,K,hK,?_⟩
  intro I _ _ _ D P Q j κ hκ hDT hDF hT hF hR hQ ω
  let y := ‖ω‖*κ
  have hTrace : (ω • P).trace.re ≤ S*y := by
    rw [Matrix.trace_smul,smul_eq_mul]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,show S*y=‖ω‖*(S*κ) by dsimp only [y]; ring]
    exact mul_le_mul_of_nonneg_left hT (norm_nonneg _)
  have hT₀ : (D+ω • P).trace.re ≤ t₀+S*y := by
    rw [Matrix.trace_add,Complex.add_re]
    exact add_le_add hDT hTrace
  have hScale : ginibreComplexFrobeniusSq (ω • P) ≤ (H/b)*y^2 := by
    rw [show ginibreComplexFrobeniusSq (ω • P)=‖ω‖^2*ginibreComplexFrobeniusSq P by
      simp only [ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]]
    apply (mul_le_mul_of_nonneg_left hF (sq_nonneg _)).trans_eq
    dsimp only [y]
    ring
  have hF₀ : ginibreComplexFrobeniusSq (D+ω • P) ≤ 2*h₀+(2*(H/b))*y^2 := by
    apply (ginibreComplexFrobeniusSq_add_le D (ω • P)).trans
    linarith only [hDF,hScale]
  have hR₀ : (ω • Q).rank ≤ r₀*j := by
    rw [show ω • Q = (ω • (1:Matrix I I ℂ))*Q by rw [Matrix.smul_mul,Matrix.one_mul]]
    exact (Matrix.rank_mul_le_right _ _).trans hR
  have hQ₀ : ‖ω • Q‖ ≤ B^j*y := by
    rw [norm_smul,show B^j*y=‖ω‖*(B^j*κ) by dsimp only [y]; ring]
    exact mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
  rw [smul_add,← add_assoc,add_assoc (1:Matrix I I ℂ) D]
  apply (norm_det_ginibreLowRank_le_gaussian_reserve (D+ω • P) (ω • Q) (one_le_pow₀ hB)
    (half_pos hθ) hT₀ hF₀ hR₀ hQ₀).trans
  apply Real.exp_le_exp.mpr
  have hquad : 2*(2*(H/(b:ℝ)))+ε ≤ θ := by
    have h := (div_lt_iff₀ hθ).mp hb
    have hh : 8*H/(b:ℝ) ≤ θ := (div_le_iff₀ hb').mpr (by linarith only [h])
    calc
      _ = (8*H/(b:ℝ))/2+θ/2 := by dsimp only [ε]; ring
      _ ≤ _ := by linarith only [hh]
  have hj : (j:ℝ) ≤ 1+(j:ℝ)^2 := by nlinarith only [sq_nonneg ((j:ℝ)-1)]
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hRj : ((r₀:ℝ)*(j:ℝ))*(7+(j:ℝ)*Real.log B) ≤ (r₀:ℝ)*(7+Real.log B)*(1+(j:ℝ)^2) := by
    calc
      _ = (r₀:ℝ)*(7*(j:ℝ)+(j:ℝ)^2*Real.log B) := by ring
      _ ≤ (r₀:ℝ)*(7*(1+(j:ℝ)^2)+(1+(j:ℝ)^2)*Real.log B) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact add_le_add (mul_le_mul_of_nonneg_left hj (by norm_num))
          (mul_le_mul_of_nonneg_right (by linarith) hlog)
      _ = _ := by ring
  have hSq : (S+(r₀:ℝ)*(j:ℝ))^2/(4*ε) ≤ ((S^2+(r₀:ℝ)^2)/θ)*(1+(j:ℝ)^2) := by
    rw [show 4*ε=2*θ by dsimp only [ε]; ring,← div_div,div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hθ]
    nlinarith only [sq_nonneg (S-(r₀:ℝ)*(j:ℝ)),sq_nonneg (r₀:ℝ),
      mul_nonneg (sq_nonneg S) (sq_nonneg (j:ℝ))]
  have hY := mul_le_mul_of_nonneg_right hquad (sq_nonneg y)
  rw [Real.log_pow,Nat.cast_mul]
  change t₀+2*(2*h₀)+(r₀:ℝ)*(j:ℝ)*(7+(j:ℝ)*Real.log B) +
    (S+(r₀:ℝ)*(j:ℝ))^2/(4*ε)+(2*(2*(H/(b:ℝ)))+ε)*y^2 ≤ K*(1+(j:ℝ)^2)+θ*y^2
  dsimp only [K]
  have hConst : t₀+4*h₀ ≤ (t₀+4*h₀)*(1+(j:ℝ)^2) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  nlinarith only [hSq,hRj,hY,hConst]

end NHBandPoisson
