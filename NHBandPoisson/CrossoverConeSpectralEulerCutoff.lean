module

public import NHBandPoisson.CrossoverConeSpectralEulerSmooth
public import NHBandPoisson.QuadraticTaylorRemainderLipschitz
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Compactly supported extensions give admissible Gaussian Euler tests
for every local smooth radial observable at simple spectrum. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "V[" k "]" => Fin k → ℝ

private theorem exists_compact_smooth_extension {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (hF : ContDiffAt ℝ 3 F 0) :
    ∃ G, ContDiff ℝ 3 G ∧ HasCompactSupport G ∧ G =ᶠ[𝓝 0] F := by
  let S := {u | ContDiffAt ℝ 3 F u}
  have hS : S ∈ 𝓝 0 := hF.eventually (by norm_num)
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp hS
  let φ : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
    ⟨δ/4,δ/2,by positivity,by linarith⟩
  let G := (φ : EuclideanSpace ℝ ι → ℝ) * F
  have hSub' : tsupport φ ⊆ S := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show φ.rOut < δ by dsimp [φ]; linarith)).trans hSub
  refine ⟨G,?_,φ.hasCompactSupport.mul_right,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro u
    by_cases hu : u ∈ tsupport φ
    · exact φ.contDiff.contDiffAt.mul (hSub' hu)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hu] with v hv
      have hv' : φ v = 0 := by
        by_contra h
        exact hv (subset_tsupport φ h)
      simp [G,hv']
  · filter_upwards [φ.eventuallyEq_one] with u hu
    change φ u * F u = F u
    change φ u = 1 at hu
    rw [hu,one_mul]

private theorem quadraticTaylorRemainder_eq_gaussianJet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    let e (i : ι) := (PiLp.single 2 i 1 : EuclideanSpace ℝ ι)
    let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ fderiv ℝ G 0 (e i))
    let Q : Matrix ι ι ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ G) 0 (e i) (e j)
    quadraticTaylorRemainder G u = G u - crossoverGaussianQuadraticJet (G 0) a Q u := by
  intro e a Q
  let D := fderiv ℝ G 0
  let H := fderiv ℝ (fderiv ℝ G) 0
  have hrep : (∑ i, u i • e i) = u := by
    simpa only [e,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun ι ℝ).sum_repr u
  have hD : D u = ∑ i, a i * u i := by
    nth_rw 1 [← hrep]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (a i)
  have hH : H u u = ∑ i,∑ j,Q i j*(u i*u j) := by
    conv_lhs => rw [← hrep]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
    have hSwap : (∑ i,∑ j,Q i j*(u i*u j)) = ∑ j,∑ i,Q i j*(u i*u j) := Finset.sum_comm
    rw [hSwap]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      change u i * (u j * Q j i) = Q j i * (u j * u i)
      ring
  unfold quadraticTaylorRemainder crossoverGaussianQuadraticJet
  change G u - G 0 - D u - H u u / 2 = _
  rw [hD,hH]
  ring

theorem exists_crossoverGaussianQuadraticRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : EuclideanSpace ℝ ι → ℝ) (hG : ContDiff ℝ 3 G) (hSupp : HasCompactSupport G) :
    let e (i : ι) := (PiLp.single 2 i 1 : EuclideanSpace ℝ ι)
    let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ fderiv ℝ G 0 (e i))
    let Q : Matrix ι ι ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ G) 0 (e i) (e j)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |G u - crossoverGaussianQuadraticJet (G 0) a Q u| ≤ C * ‖u‖ ^ 3 := by
  intro e a Q
  have hB : BddAbove (Set.range (fun u ↦ ‖iteratedFDeriv ℝ 3 G u‖)) :=
    (hG.continuous_iteratedFDeriv' (m := 3)).norm.bddAbove_range_of_hasCompactSupport
      (hSupp.iteratedFDeriv (𝕜 := ℝ) 3).norm
  obtain ⟨D,hD⟩ := hB
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C,hC,fun u ↦ ?_⟩
  have h := norm_sub_quadraticTaylorRemainder_le hG (R := ‖u‖) (norm_nonneg u) hC
    (fun z _ ↦ (hD ⟨z,rfl⟩).trans (le_max_left _ _)) (x := u) (y := 0) le_rfl (by simp)
  have h₀ : quadraticTaylorRemainder G 0 = 0 := by simp [quadraticTaylorRemainder]
  rw [h₀,sub_zero,sub_zero,quadraticTaylorRemainder_eq_gaussianJet G u,Real.norm_eq_abs] at h
  convert h using 1
  ring

private theorem euclidean_axis_deriv_of_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : EuclideanSpace ℝ ι → ℝ) (hG : ContDiff ℝ 3 G) (i : ι) :
    let e := (PiLp.single 2 i 1 : EuclideanSpace ℝ ι)
    let g (t : ℝ) := G (PiLp.single 2 i t)
    deriv g 0 = fderiv ℝ G 0 e ∧ deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ G) 0 e e := by
  intro e g
  let L : ℝ →L[ℝ] EuclideanSpace ℝ ι := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hL (t : ℝ) : L t = PiLp.single 2 i t := by ext j; by_cases h : j = i <;> simp [L,e,h]
  have he : L 1 = e := hL 1
  have hz : L 0 = 0 := L.map_zero
  have hg : g = G ∘ L := funext fun t ↦ by simp only [g,Function.comp_apply,hL]
  rw [hg]
  constructor
  · have h := (hG.differentiable (by norm_num) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 L.hasDerivAt hz.symm
    rw [he] at h
    exact h.deriv
  · have hstep : iteratedDeriv 2 (G ∘ L) = deriv (deriv (G ∘ L)) := by
      rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
    rw [← hstep,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hG 0 (by norm_num)]
    change iteratedFDeriv ℝ 2 G (L 0) (fun _ ↦ L 1) = _
    rw [iteratedFDeriv_two_apply,hz,he]

set_option maxHeartbeats 1200000 in
theorem exists_crossoverConeSpectralEulerExtension_radial_generator {k : ℕ} (f : V[k+1] → ℝ)
    {x : V[k+1]} (hx : StrictMono x) (hf : ContDiffAt ℝ 3 f x) :
    let μ := multivariateGaussian (0 : E[k+1]) (1 : Matrix K[k+1] K[k+1] ℝ)
    ∃ G : E[k+1] → ℝ, ContDiff ℝ 3 G ∧ HasCompactSupport G ∧
      G =ᶠ[𝓝 0] crossoverConeSpectralEulerTest f x ∧
      Tendsto (fun ε : ℝ ↦ ((∫ u, G (crossoverGaussianEulerVector ε (crossoverCholeskyEulerDrift (k+1)) u) ∂μ) -
        G 0) / ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * crossoverConeRadialLaplacian f x)) := by
  intro μ
  let F := crossoverConeSpectralEulerTest f x
  have hF : ContDiffAt ℝ 3 F 0 := contDiffAt_crossoverConeSpectralEulerTest (by norm_num) f hx hf
  obtain ⟨G,hG,hSupp,hNear⟩ := exists_compact_smooth_extension F hF
  let e (d : K[k+1]) := (PiLp.single 2 d 1 : E[k+1])
  let a : E[k+1] := WithLp.toLp 2 (fun i ↦ fderiv ℝ G 0 (e i))
  let Q : Matrix K[k+1] K[k+1] ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ G) 0 (e i) (e j)
  let H (d : K[k+1]) (t : ℝ) := F (PiLp.single 2 d t)
  have hNearAxis (d : K[k+1]) :
      (fun t ↦ G (PiLp.single 2 d t)) =ᶠ[𝓝 (0 : ℝ)] H d := by
    have hSame (t : ℝ) : PiLp.single 2 d t = t • e d := by
      ext i
      by_cases h : i = d <;> simp [e,h]
    have hT : Tendsto (fun t : ℝ ↦ PiLp.single 2 d t) (𝓝 0) (𝓝 (0 : E[k+1])) := by
      simp_rw [hSame]
      have hc : Continuous (fun t : ℝ ↦ t • e d) := continuous_id.smul continuous_const
      simpa only [zero_smul] using hc.continuousAt.tendsto (x := (0 : ℝ))
    exact hNear.comp_tendsto hT
  have hA (d : K[k+1]) : a d = deriv (H d) 0 := by
    rw [← (hNearAxis d).deriv_eq]
    exact (euclidean_axis_deriv_of_contDiff G hG d).1.symm
  have hQ (d : K[k+1]) : Q d d = deriv (deriv (H d)) 0 := by
    rw [← (hNearAxis d).deriv.deriv_eq]
    exact (euclidean_axis_deriv_of_contDiff G hG d).2.symm
  have hGen : crossoverCholeskyEulerGenerator (k+1) a Q = (1 / 2 : ℝ) * crossoverConeRadialLaplacian f x := by
    have hAxis := crossoverCholeskyEulerGenerator_sorted_log_spectral_axes f hx (hf.of_le (by norm_num))
    change crossoverCholeskyEulerGenerator (k+1) (WithLp.toLp 2 (fun d ↦ deriv (H d) 0))
      (Matrix.diagonal (fun d ↦ deriv (deriv (H d)) 0)) = _ at hAxis
    unfold crossoverCholeskyEulerGenerator at hAxis ⊢
    simpa only [hA,hQ,Matrix.diagonal_apply_eq,WithLp.toLp_ofLp] using hAxis
  obtain ⟨C,hC,hRem⟩ := exists_crossoverGaussianQuadraticRemainder G hG hSupp
  have hTendsto := tendsto_crossoverCholeskyEulerTest_generator (k+1) G hG.continuous a Q hC hRem
  rw [hGen] at hTendsto
  exact ⟨G,hG,hSupp,hNear,hTendsto⟩

end NHBandPoisson
