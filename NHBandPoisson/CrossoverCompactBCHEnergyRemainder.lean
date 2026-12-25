module

public import NHBandPoisson.CrossoverBCHCubicLogarithm

/-! The local squared Hermitian log has an explicit commutator
quartic and a fifth-order remainder. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem norm_crossoverAngularBCHCubicTerm_le (X Y : M) {r : ℝ}
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) : ‖crossoverAngularBCHCubicTerm X Y‖≤r^3 := by
  let K := X*Y-Y*X
  have hr : 0≤r := (norm_nonneg X).trans hX
  have hK : ‖K‖≤2*r^2 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    calc
      _ ≤ r*r+r*r := by gcongr
      _ = _ := by ring
  have hXK : ‖X*K‖≤r*(2*r^2) := (norm_mul_le _ _).trans (by gcongr)
  have hKX : ‖K*X‖≤(2*r^2)*r := (norm_mul_le _ _).trans (by gcongr)
  have hYK : ‖Y*K‖≤r*(2*r^2) := (norm_mul_le _ _).trans (by gcongr)
  have hKY : ‖K*Y‖≤(2*r^2)*r := (norm_mul_le _ _).trans (by gcongr)
  have hD : ‖X*K-K*X-(Y*K-K*Y)‖≤8*r^3 :=
    (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hXK hKX))
      ((norm_sub_le _ _).trans (add_le_add hYK hKY))).trans_eq (by ring))
  change ‖(-(1/12):ℂ) • (X*K-K*X-(Y*K-K*Y))‖≤_
  have hf : ‖(-(1/12):ℂ)‖=1/12 := by
    rw [show (-(1/12):ℂ)=((-(1/12:ℝ):ℝ):ℂ) by push_cast; rfl,Complex.norm_real]
    norm_num
  rw [norm_smul,hf]
  nlinarith only [hD,pow_nonneg hr 3]

set_option maxHeartbeats 4500000 in
theorem exists_abs_ginibreHilbertSchmidtSq_logProduct_commutator_quintic_le (hk : 0<k) :
    ∃ D δ : ℝ,0<D ∧ 0<δ ∧ ∀ X Y : M,X.IsHermitian → Y.IsHermitian → ∀ r : ℝ,
      ‖X‖≤r → ‖Y‖≤r → r≤δ →
      |ginibreHilbertSchmidtSq (ginibreHermitianLogProduct X Y)-ginibreHilbertSchmidtSq (X+Y)+
        ginibreHilbertSchmidtSq (X*Y-Y*X)/12|≤D*r^5 := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨A,d,hA,hd,hBCH⟩ := exists_norm_ginibreHermitianLogProduct_sub_crossoverBCHCubic_le hk
  obtain ⟨e,he,_,hHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  let δ := min 1 (min d (e/2))
  let D := (k:ℝ)*(4*A+(1+A)*(3+A))
  refine ⟨D,δ,by unfold D; positivity,lt_min zero_lt_one (lt_min hd (half_pos he)),?_⟩
  intro X Y hXH hYH r hX hY hr
  let S := X+Y
  let T := ginibreAngularBCHCommutator X Y
  let C := crossoverAngularBCHCubicTerm X Y
  let Z := ginibreHermitianLogProduct X Y
  let R := Z-(S+T+C)
  let U := C+R
  let V := T+U
  have hr₀ : 0≤r := (norm_nonneg X).trans hX
  have hr₁ : r≤1 := hr.trans (min_le_left _ _)
  have hrd : r≤d := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hre : r<e := (hr.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self he)
  have hS : ‖S‖≤2*r := (norm_add_le _ _).trans ((add_le_add hX hY).trans_eq (by ring))
  have hT : ‖T‖≤r^2 := norm_ginibreAngularBCHCommutator_le X Y hX hY
  have hC : ‖C‖≤r^3 := norm_crossoverAngularBCHCubicTerm_le X Y hX hY
  have hR : ‖R‖≤A*r^4 := hBCH X Y r hX hY hrd
  have h43 : r^4≤r^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr₀ 3) hr₁
  have h32 : r^3≤r^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hr₁
  have hU : ‖U‖≤(1+A)*r^3 :=
    (norm_add_le _ _).trans ((add_le_add hC (hR.trans (mul_le_mul_of_nonneg_left h43 hA.le))).trans_eq (by ring))
  have hV : ‖V‖≤(2+A)*r^2 := by
    exact (norm_add_le _ _).trans ((add_le_add hT (hU.trans
      (mul_le_mul_of_nonneg_left h32 (by positivity)))).trans_eq (by ring))
  let Q := T^2+S*C+C*S
  let E := Z^2-(S^2+(S*T+T*S)+Q)
  have hE : E=(S*R+R*S)+(U*V+T*U) := by
    dsimp only [E,Q,V,U,R]
    noncomm_ring
  have hSRE : ‖S*R+R*S‖≤4*A*r^5 := by
    have h₁ : ‖S*R‖≤(2*r)*(A*r^4) := (norm_mul_le _ _).trans (by gcongr)
    have h₂ : ‖R*S‖≤(A*r^4)*(2*r) := (norm_mul_le _ _).trans (by gcongr)
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hUV : ‖U*V+T*U‖≤(1+A)*(3+A)*r^5 := by
    have h₁ : ‖U*V‖≤((1+A)*r^3)*((2+A)*r^2) := (norm_mul_le _ _).trans (by gcongr)
    have h₂ : ‖T*U‖≤r^2*((1+A)*r^3) := (norm_mul_le _ _).trans (by gcongr)
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hENorm : ‖E‖≤(4*A+(1+A)*(3+A))*r^5 := by
    rw [hE]
    exact (norm_add_le _ _).trans ((add_le_add hSRE hUV).trans_eq (by ring))
  have hS₀ : (S*T).trace=0 := trace_ginibreAngularBCHCommutator_cross X Y
  have hCross : (S*T+T*S).trace=0 := by rw [Matrix.trace_add,Matrix.trace_mul_comm T S,hS₀,add_zero]
  have hQ : Q.trace.re=-(ginibreHilbertSchmidtSq (X*Y-Y*X))/12 :=
    re_trace_crossoverAngularBCH_quartic X Y hXH hYH
  have hTr : E.trace.re=(Z^2).trace.re-(S^2).trace.re+ginibreHilbertSchmidtSq (X*Y-Y*X)/12 := by
    dsimp only [E]
    rw [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_add,hCross,add_zero,Complex.sub_re,Complex.add_re,hQ]
    ring
  have hSH : S.IsHermitian := hXH.add hYH
  have hZH : Z.IsHermitian := hHerm X Y hXH hYH (hX.trans_lt hre) (hY.trans_lt hre)
  change |ginibreHilbertSchmidtSq Z-ginibreHilbertSchmidtSq S+ginibreHilbertSchmidtSq (X*Y-Y*X)/12|≤_
  rw [ginibreHilbertSchmidtSq,ginibreHilbertSchmidtSq,hZH.eq,hSH.eq,← pow_two,← pow_two,← hTr]
  refine (Complex.abs_re_le_norm _).trans ((norm_trace_le_card_mul_ginibreMatrixOperatorNorm _).trans ?_)
  exact (mul_le_mul_of_nonneg_left hENorm (Nat.cast_nonneg _)).trans_eq (by unfold D; ring)

end NHBandPoisson
