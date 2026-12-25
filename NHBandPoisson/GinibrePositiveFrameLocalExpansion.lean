module

public import NHBandPoisson.GinibrePositiveFrameLogTraceTaylor
public import NHBandPoisson.GinibreL2InversePerturbation
public import NHBandPoisson.SchurFlagFrameIncrements

/-! Positive-frame Taylor expansion in the two neighboring Gram deviations. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ

theorem norm_trace_le_card_mul_l2_opNorm (A : M) :
    |A.trace.re| ≤ (k+1:ℝ)*‖A‖ := by
  refine (Complex.abs_re_le_norm A.trace).trans ((norm_sum_le _ _).trans ?_)
  calc
    (∑ i : I, ‖A i i‖) ≤ ∑ _i : I, ‖A‖ := Finset.sum_le_sum fun i _ ↦ by
      let v : EuclideanSpace ℂ I := PiLp.single 2 i 1
      have hv : ‖v‖=1 := by simp [v,PiLp.norm_single]
      have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ ⇑v)) i).trans
        (A.l2_opNorm_mulVec v)
      rw [hv,mul_one] at h
      simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using h
    _ = _ := by simp [nsmul_eq_mul]

theorem abs_eigenvalue_le_l2_opNorm (A : M) (hA : A.IsHermitian) (i : I) :
    |hA.eigenvalues i|≤‖A‖ := by
  simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real i)

private theorem one_add_inv_expansion (B : M) (hB : ‖B‖≤1/4) :
    ‖((1:M)+B)⁻¹‖≤2 ∧
      ((1:M)+B)⁻¹-(1-B+B*B) = -(((1:M)+B)⁻¹*B*B*B) := by
  let C := (1:M)+B
  have hOne : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (one_mul _)
  have hC : IsUnit C.det ∧ ‖C⁻¹‖ ≤ 2 := by
    have h := isUnit_det_ginibrePerturbed_and_inverse_le (1:M) C (by simp)
      (show (1/2:ℝ)<1 by norm_num) (by
        simpa only [hOne,norm_one,one_mul,C,add_sub_cancel_left] using
          (hB.trans (by norm_num : (1/4:ℝ)≤1/2)))
    simpa only [hOne,norm_one,mul_one,show (1-(1/2:ℝ))⁻¹=2 by norm_num] using h
  refine ⟨hC.2,?_⟩
  have hLeft : C*(1-B+B*B) = 1+B*B*B := by dsimp [C]; noncomm_ring
  have h := congrArg (fun A : M ↦ C⁻¹*A) hLeft
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hC.1,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    ← Matrix.mul_assoc C⁻¹ (B*B) B,← Matrix.mul_assoc C⁻¹ B B] at h
  change C⁻¹-(1-B+B*B) = -(C⁻¹*B*B*B)
  rw [h]
  abel

def ginibrePositiveGramDeviation (A B : M) : M :=
  (1/3:ℂ) • ((((1:M)+B)⁻¹-1)+A)

theorem ginibrePositiveGramDeviation_bounds (A B : M) (hB : ‖B‖≤1/4) :
    let u := ‖A‖+‖B‖
    let H := ginibrePositiveGramDeviation A B
    let Z := (1/3:ℂ) • (A-B)
    u≤1/4 →
      ‖Z‖≤u/3 ∧ ‖H‖≤u ∧ ‖H-Z‖≤u^2 ∧
      ‖H-(Z+(1/3:ℂ) • (B*B))‖≤u^3 := by
  dsimp only
  intro hu
  let u := ‖A‖+‖B‖
  let H := ginibrePositiveGramDeviation A B
  let Z := (1/3:ℂ) • (A-B)
  let D := (1/3:ℂ) • (B*B)
  let R := ((1:M)+B)⁻¹-(1-B+B*B)
  have hScalar : ‖(1/3:ℂ)‖=1/3 := by norm_num
  have hB₀ : ‖B‖≤u := le_add_of_nonneg_left (norm_nonneg _)
  have hu₀ : 0≤u := by positivity
  have hInv := one_add_inv_expansion B hB
  have hR : ‖R‖≤2*‖B‖^3 := by
    change ‖((1:M)+B)⁻¹-(1-B+B*B)‖≤_
    rw [hInv.2,norm_neg]
    have h₀ : ‖((1:M)+B)⁻¹*B‖≤2*‖B‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hInv.1 (norm_nonneg _))
    calc
      _ ≤ ‖((1:M)+B)⁻¹*B*B‖*‖B‖ := norm_mul_le _ _
      _ ≤ (‖((1:M)+B)⁻¹*B‖*‖B‖)*‖B‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ((2*‖B‖)*‖B‖)*‖B‖ := by gcongr
      _ = _ := by ring
  have hE : H=Z+D+(1/3:ℂ) • R := by
    dsimp only [H,ginibrePositiveGramDeviation,Z,D,R]
    rw [← smul_add,← smul_add]
    congr 1
    abel
  have hZ : ‖Z‖≤u/3 := by
    rw [show Z=(1/3:ℂ) • (A-B) from rfl,norm_smul,hScalar,div_eq_mul_inv u,one_div,mul_comm 3⁻¹]
    exact mul_le_mul_of_nonneg_right (norm_sub_le A B) (by positivity)
  have hD : ‖D‖≤u^2/3 := by
    rw [show D=(1/3:ℂ) • (B*B) from rfl,norm_smul,hScalar]
    calc
      _ ≤ (1/3:ℝ)*(‖B‖*‖B‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ (1/3:ℝ)*(u*u) := by gcongr
      _ = _ := by ring
  have hTail : ‖(1/3:ℂ) • R‖≤(2/3)*u^3 := by
    rw [norm_smul,hScalar]
    calc
      _ ≤ (1/3:ℝ)*(2*‖B‖^3) := by gcongr
      _ ≤ (1/3:ℝ)*(2*u^3) := by gcongr
      _ = _ := by ring
  have hEq : H-Z=D+(1/3:ℂ) • R := by rw [hE]; abel
  have hLocal : ‖H-Z‖≤u^2 := by
    rw [hEq]
    refine (norm_add_le _ _).trans ((add_le_add hD hTail).trans ?_)
    nlinarith [mul_nonneg (sq_nonneg u) (show 0≤1-u by linarith)]
  refine ⟨hZ,?_,hLocal,?_⟩
  · change ‖H‖≤u
    rw [show H=(H-Z)+Z by abel]
    refine (norm_add_le _ _).trans ((add_le_add hLocal hZ).trans ?_)
    nlinarith [mul_nonneg hu₀ (show 0≤1/4-u by linarith)]
  · change ‖H-(Z+D)‖≤u^3
    rw [hE,add_sub_cancel_left]
    exact hTail.trans (mul_le_of_le_one_left (by positivity) (by norm_num))

def ginibrePositiveLocalAction (q : ℝ) (H : M) : ℝ :=
  Real.log ((1:M)+H).det.re + q*(((1:M)+H)⁻¹-1).trace.re

def ginibrePositiveGramQuadratic (q : ℝ) (A B : M) : ℝ :=
  ((1-q)/3)*(A.trace.re-B.trace.re+(B*B).trace.re) +
    ((2*q-1)/18)*((A-B)*(A-B)).trace.re

theorem abs_ginibrePositiveLocalAction_sub_gramQuadratic
    (A B : M) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {q : ℝ} (hq : 0≤q) (hq' : q≤1) (hu : ‖A‖+‖B‖≤1/4) :
    |ginibrePositiveLocalAction q (ginibrePositiveGramDeviation A B) -
        ginibrePositiveGramQuadratic q A B| ≤
      6*(k+1:ℝ)*(‖A‖+‖B‖)^3 := by
  let u := ‖A‖+‖B‖
  let H := ginibrePositiveGramDeviation A B
  let Z := (1/3:ℂ) • (A-B)
  let D := (1/3:ℂ) • (B*B)
  let c := (k+1:ℝ)
  have hu₀ : 0≤u := by positivity
  have hc : 0≤c := by positivity
  have hBn : ‖B‖≤1/4 := (le_add_of_nonneg_left (norm_nonneg A)).trans hu
  obtain ⟨hZ,hH,hHZ,hHZD⟩ := ginibrePositiveGramDeviation_bounds A B hBn hu
  change ‖Z‖≤u/3 at hZ
  change ‖H‖≤u at hH
  change ‖H-Z‖≤u^2 at hHZ
  change ‖H-(Z+D)‖≤u^3 at hHZD
  have hHerm : H.IsHermitian := by
    apply (((Matrix.PosDef.one.isHermitian.add hB).inv.sub Matrix.PosDef.one.isHermitian).add hA).smul
    show star (1/3:ℂ) = 1/3
    simp
  have hTaylor := abs_ginibrePositiveLogTrace_sub_quadratic H hHerm hq hq'
    (fun i ↦ (abs_eigenvalue_le_l2_opNorm H hHerm i).trans
      (hH.trans (hu.trans (by norm_num))))
  have hTail : |ginibrePositiveLocalAction q H -
      ((1-q)*H.trace.re+(q-1/2)*(H*H).trace.re)|≤4*c*u^3 := by
    change _ ≤ _ at hTaylor
    refine hTaylor.trans ?_
    have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun (i : I) _ ↦
      pow_le_pow_left₀ (abs_nonneg _) ((abs_eigenvalue_le_l2_opNorm H hHerm i).trans hH) 3)
    simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hSum
    calc
      _ ≤ 4*(c*u^3) := mul_le_mul_of_nonneg_left hSum (by norm_num)
      _ = _ := by ring
  have hTrace₁ : |H.trace.re-(Z+D).trace.re|≤c*u^3 := by
    rw [← Complex.sub_re,← Matrix.trace_sub]
    exact (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left hHZD hc)
  have hTrace₂ : |(H*H).trace.re-(Z*Z).trace.re|≤2*c*u^3 := by
    have hZn : ‖Z‖≤u := hZ.trans (by linarith)
    have h₁ := (norm_mul_le (H-Z) H).trans (mul_le_mul hHZ hH (norm_nonneg _) (by positivity))
    have h₂ := (norm_mul_le Z (H-Z)).trans (mul_le_mul hZn hHZ (norm_nonneg _) hu₀)
    rw [← Complex.sub_re,← Matrix.trace_sub]
    refine (norm_trace_le_card_mul_l2_opNorm _).trans ?_
    rw [show H*H-Z*Z=(H-Z)*H+Z*(H-Z) by noncomm_ring]
    calc
      _ ≤ c*(‖(H-Z)*H‖+‖Z*(H-Z)‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hc
      _ ≤ c*(u^2*u+u*u^2) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc
      _ = _ := by ring
  have hQuad : (1-q)*(Z+D).trace.re+(q-1/2)*(Z*Z).trace.re =
      ginibrePositiveGramQuadratic q A B := by
    dsimp only [Z,D,ginibrePositiveGramQuadratic]
    rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul]
    simp only [smul_eq_mul,Complex.mul_re]
    norm_num
    ring
  have hE : ginibrePositiveLocalAction q H-ginibrePositiveGramQuadratic q A B =
      (ginibrePositiveLocalAction q H-((1-q)*H.trace.re+(q-1/2)*(H*H).trace.re))+
      ((1-q)*(H.trace.re-(Z+D).trace.re)+(q-1/2)*((H*H).trace.re-(Z*Z).trace.re)) := by
    rw [← hQuad]
    ring
  change |ginibrePositiveLocalAction q H-ginibrePositiveGramQuadratic q A B|≤6*c*u^3
  rw [hE]
  refine (abs_add_le _ _).trans ((add_le_add hTail (abs_add_le _ _)).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq')]
  have hq₁ : 1-q≤1 := by linarith
  have hq₂ : |q-1/2|≤1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ ≤ 4*c*u^3+((1:ℝ)*(c*u^3)+(1/2)*(2*c*u^3)) := by
      apply add_le_add_right
      exact add_le_add (mul_le_mul hq₁ hTrace₁ (abs_nonneg _) (by norm_num))
        (mul_le_mul hq₂ hTrace₂ (abs_nonneg _) (by norm_num))
    _ ≤ _ := by ring_nf; rfl

end NHBandPoisson
