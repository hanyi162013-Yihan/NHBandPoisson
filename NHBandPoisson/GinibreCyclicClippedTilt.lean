module

public import NHBandPoisson.GinibreClippedLocalRemainder
public import NHBandPoisson.GinibreCyclicClippedMean
public import NHBandPoisson.GinibreGaussianCubicTilt
public import NHBandPoisson.GaussianBoundedCovarianceLinearMoment

/-! Exponential moments of a cyclic sum of clipped local cubic remainders. -/

@[expose] public noncomputable section

open Asymptotics MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

variable {K : Type*} [Fintype K] [DecidableEq K]
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)

theorem exists_ginibreAdjacentClippedCubicTiltOn_bounds {f : E → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (hCubic : f =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3))
    (B : ℝ) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧
      ∀ {J : Type*} [Fintype J] [DecidableEq J] {v : ℝ≥0} {S : Matrix (J × K) (J × K) ℝ},
        0<v → S.PosSemidef → ((v:ℝ) • (1:Matrix (J × K) (J × K) ℝ)-S).PosSemidef →
        ∀ (I : Finset J) (e : Equiv.Perm J), (∀ i, e.symm i≠i) → ∀ {T : ℝ}, 0<T → T≤δ →
        ∀ t : ℝ, (v:ℝ)*|t|≤B →
        let μ := multivariateGaussian (0:EuclideanSpace ℝ (J × K)) S
        let F := ginibreAdjacentSumOn I e (f ∘ ginibreEuclideanClip T)
        let a := C*|t| *(v:ℝ)^2*Fintype.card J
        Integrable (fun x ↦ Real.exp (t*F x)) μ ∧
          Real.exp (-a) ≤ (∫ x, Real.exp (t*F x) ∂μ) ∧
          (∫ x, Real.exp (t*F x) ∂μ) ≤ Real.exp a := by
  obtain ⟨c,r,hc,hr,P,hLocal⟩ := exists_ginibreClippedLocalRemainder hf hCubic
  obtain ⟨c₀,hc₀,hTilt⟩ := exists_integral_exp_ginibreGaussianTilt_le_of_gradient_uniform
  let d := (Fintype.card (Fin 2 × K):ℝ)
  let A := 4*c^2*d
  let k₀ := (Real.pi/2)^2*A/2
  let U := k₀*B^2
  let M := 3*c*d^2
  let C := 1+M+c₀*k₀*|B| *Fintype.card K
  let δ := min (r/(4*(Real.sqrt d+1))) (1/(32*(U+1)))
  have hA : 0≤A := by unfold A d; positivity
  have hk₀ : 0≤k₀ := by unfold k₀; positivity
  have hU : 0≤U := mul_nonneg hk₀ (sq_nonneg _)
  have hM : 0≤M := by unfold M; positivity
  have hC : 0<C := by unfold C; positivity
  have hδ : 0<δ := by unfold δ; exact lt_min (by positivity) (by positivity)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro J _ _ v S hv hS hCov I e he T hT hTδ t ht μ F a
  let D := EuclideanSpace ℝ (J × K)
  let G := f ∘ ginibreEuclideanClip (I:=Fin 2 × K) T
  let m := ∫ x, F x ∂μ
  let b := (v:ℝ)/2*(Real.pi/2*t)^2*A
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hTr : 2*T*Real.sqrt d<r := by
    have h := hTδ.trans (min_le_left _ _)
    have h' := (le_div_iff₀ (by positivity : 0<4*(Real.sqrt d+1))).mp h
    nlinarith only [h',hT,Real.sqrt_nonneg d,hr]
  obtain ⟨hG,hGB,hG4,hGD⟩ := hLocal hT hTr
  have hF : ContDiff ℝ 1 F := contDiff_ginibreAdjacentSumOn I e hG
  let cap := c*(2*T*Real.sqrt d)^3
  have hFcap (x : D) : |F x|≤(∑ _ ∈ I, cap) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hGB _)
  have hInt : Integrable (fun x ↦ Real.exp (t*F x)) μ :=
    integrable_exp_of_measurable_abs_le (hF.continuous.measurable.const_mul t)
      (fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hFcap x) (abs_nonneg _))
  obtain ⟨hFI,hm⟩ := abs_integral_ginibreAdjacentSumOn_le I hS hCov e he hT hc.le P hG.continuous hG4
  have hm' : |t*m|≤M*|t| *(v:ℝ)^2*Fintype.card J := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by unfold M; ring)
  have hB : 0≤B := (mul_nonneg hv'.le (abs_nonneg t)).trans ht
  have hb : b=k₀*(v:ℝ)*|t|^2 := by
    unfold b k₀
    rw [sq_abs]
    ring
  have hbv : b*(v:ℝ)≤U := by
    rw [hb,show k₀*(v:ℝ)*|t|^2*(v:ℝ)=k₀*((v:ℝ)*|t|)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) hk₀
  have hCut : 2*b*(2*T)^2≤(4*(v:ℝ))⁻¹ := by
    have h := (le_div_iff₀ (by positivity : 0<32*(U+1))).mp
      (hTδ.trans (min_le_right _ _))
    have hUT : 32*U*T≤1 := by nlinarith only [h,hT]
    have hT1 : T≤1 := by nlinarith only [h,hT,mul_nonneg hU hT.le]
    have hb0 : 0≤b := by unfold b; positivity
    have h1 : 8*U*T^2≤1/4 := by
      have h2 := mul_le_mul_of_nonneg_right hUT hT.le
      nlinarith only [h2,hT1]
    have h2 : (2*b*(2*T)^2)*(v:ℝ)≤1/4 := by
      calc
        _ = (b*(v:ℝ))*(8*T^2) := by ring
        _ ≤ U*(8*T^2) := mul_le_mul_of_nonneg_right hbv (by positivity)
        _ ≤ _ := by linarith only [h1]
    apply (mul_le_mul_iff_right₀ hv').mp
    rw [mul_comm (v:ℝ) (2*b*(2*T)^2),mul_comm (v:ℝ) ((4*(v:ℝ))⁻¹)]
    refine h2.trans_eq ?_
    field_simp
  have hCentered := hTilt hv hS hCov F hF ⟨_,hFcap⟩ (T:=2*T) (A:=A) (K:=(v:ℝ)/2)
    hA (by positivity) (norm_fderiv_ginibreAdjacentSumOn_sq_le I e hG hT hc.le hGD)
    (integral_exp_multivariateGaussian_dual_le hS hCov) t hCut
  have hbBound : c₀*(v:ℝ)^2*b*Fintype.card (J × K)≤
      c₀*k₀*|B| *Fintype.card K*|t| *(v:ℝ)^2*Fintype.card J := by
    rw [hb,abs_of_nonneg hB,Fintype.card_prod,Nat.cast_mul]
    calc
      _ = (c₀*k₀*Fintype.card K*|t| *(v:ℝ)^2*Fintype.card J)*((v:ℝ)*|t|) := by ring
      _ ≤ (c₀*k₀*Fintype.card K*|t| *(v:ℝ)^2*Fintype.card J)*B :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hShift (x : D) : Real.exp (t*F x)=Real.exp (t*m)*Real.exp (t*(F x-m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hScale : 0≤|t| *(v:ℝ)^2*Fintype.card J := by positivity
  have hMC : M≤C := by
    unfold C
    linarith only [show 0≤c₀*k₀*|B| *Fintype.card K by positivity]
  have haBound : |t*m|≤a := by
    calc
      _ ≤ M*|t| *(v:ℝ)^2*Fintype.card J := hm'
      _ = M*(|t| *(v:ℝ)^2*Fintype.card J) := by ring
      _ ≤ C*(|t| *(v:ℝ)^2*Fintype.card J) := mul_le_mul_of_nonneg_right hMC hScale
      _ = a := by unfold a; ring
  refine ⟨hInt,?_,?_⟩
  · have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all μ fun x ↦ mem_univ (t*F x)) (hFI.const_mul t) hInt
    change Real.exp (∫ x, t*F x ∂μ)≤_ at hJ
    rw [integral_const_mul] at hJ
    exact (Real.exp_le_exp.mpr (by linarith only [haBound,neg_abs_le (t*m)])).trans hJ
  · simp_rw [hShift]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hCentered (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    refine (add_le_add ((le_abs_self _).trans hm') hbBound).trans ?_
    unfold a C
    nlinarith only [show 0≤|t| *(v:ℝ)^2*Fintype.card J by positivity]

theorem exists_ginibreAdjacentClippedCubicTilt_bounds {f : E → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (hCubic : f =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3))
    (B : ℝ) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧
      ∀ {J : Type*} [Fintype J] [DecidableEq J] {v : ℝ≥0} {S : Matrix (J × K) (J × K) ℝ},
        0<v → S.PosSemidef → ((v:ℝ) • (1:Matrix (J × K) (J × K) ℝ)-S).PosSemidef →
        ∀ (e : Equiv.Perm J), (∀ i, e.symm i≠i) → ∀ {T : ℝ}, 0<T → T≤δ →
        ∀ t : ℝ, (v:ℝ)*|t|≤B →
        let μ := multivariateGaussian (0:EuclideanSpace ℝ (J × K)) S
        let F := ginibreAdjacentSum e (f ∘ ginibreEuclideanClip T)
        let a := C*|t| *(v:ℝ)^2*Fintype.card J
        Integrable (fun x ↦ Real.exp (t*F x)) μ ∧
          Real.exp (-a) ≤ (∫ x, Real.exp (t*F x) ∂μ) ∧
          (∫ x, Real.exp (t*F x) ∂μ) ≤ Real.exp a := by
  obtain ⟨δ,C,hδ,hC,H⟩ := exists_ginibreAdjacentClippedCubicTiltOn_bounds hf hCubic B
  refine ⟨δ,C,hδ,hC,?_⟩
  intro J _ _ v S hv hS hCov e he T hT hCut t ht
  exact H hv hS hCov Finset.univ e he hT hCut t ht

end NHBandPoisson
