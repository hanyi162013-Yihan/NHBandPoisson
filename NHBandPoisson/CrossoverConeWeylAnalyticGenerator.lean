module

public import NHBandPoisson.CrossoverConeWeylGaussianTransform
public import NHBandPoisson.CrossoverConeSpectralEulerCutoff

/-! The analytic Weyl kernel has the same radial generator as the
Cholesky construction, on smooth compactly supported symmetric tests. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "X[" k "]" => Fin k → ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

private theorem measurable_crossoverConeGaussianAffine {k : ℕ} (x : X[k]) (s : ℝ) :
    Measurable (fun z : E[k] ↦ x + WithLp.ofLp (s • z)) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  change Continuous (fun z : E[k] ↦ x i + s*z i)
  exact continuous_const.add ((EuclideanSpace.proj i).continuous.const_mul s)

theorem map_crossoverConeCoordinateGaussian_from_standard {k : ℕ} {T : ℝ}
    (hT : 0 < T) (x : X[k]) :
    (multivariateGaussian (0 : E[k]) (1 : Matrix (Fin k) (Fin k) ℝ)).map
      (fun z ↦ x + WithLp.ofLp (Real.sqrt T • z)) =
      Measure.pi (fun i ↦ gaussianReal (x i) T.toNNReal) := by
  rw [multivariateGaussian_zero_one,← map_pi_eq_stdGaussian]
  let a (y : X[k]) (i : Fin k) := x i + Real.sqrt T * y i
  have hToLp : Measurable (WithLp.toLp 2 : X[k] → E[k]) :=
    (MeasurableEquiv.toLp 2 X[k]).measurable
  rw [Measure.map_map (measurable_crossoverConeGaussianAffine x (Real.sqrt T)) hToLp]
  change (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).map a = _
  rw [Measure.pi_map_pi (fun i ↦ (by fun_prop : Measurable fun z : ℝ ↦ x i + Real.sqrt T*z).aemeasurable)]
  congr 1
  funext i
  have hv : NNReal.mk (Real.sqrt T ^ 2) (sq_nonneg _) = T.toNNReal := by
    apply Subtype.ext
    exact (Real.sq_sqrt hT.le).trans (Real.coe_toNNReal T hT.le).symm
  change Measure.map ((x i + ·) ∘ (Real.sqrt T * ·)) (gaussianReal 0 1) = _
  rw [← Measure.map_map (by fun_prop : Measurable (x i + ·)) (by fun_prop : Measurable (Real.sqrt T * ·)),
    gaussianReal_map_const_mul,gaussianReal_map_const_add,hv,mul_zero,zero_add,mul_one]

private theorem crossoverConeFlatLaplacian_eq_euclidean_hessianTrace {k : ℕ}
    (F : X[k] → ℝ) (x : X[k]) (hF : ContDiff ℝ 3 F) :
    let G (z : E[k]) := F (x + WithLp.ofLp z)
    let e (i : Fin k) := (PiLp.single 2 i 1 : E[k])
    crossoverConeFlatLaplacian F x = ∑ i, fderiv ℝ (fderiv ℝ G) 0 (e i) (e i) := by
  intro G e
  let U := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  have hG : ContDiff ℝ 3 G := hF.comp (contDiff_const.add U.toContinuousLinearMap.contDiff)
  unfold crossoverConeFlatLaplacian
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L : ℝ →L[ℝ] E[k] := (ContinuousLinearMap.id ℝ ℝ).smulRight (e i)
  have hL (t : ℝ) : L t = PiLp.single 2 i t := by
    ext j
    by_cases h : j = i <;> simp [L,e,h]
  have hd : (fun y : ℝ ↦ F (update x i y)) = (fun t : ℝ ↦ (G ∘ L) (t - x i)) := by
    funext t
    change F (update x i t) = F (x + WithLp.ofLp (L (t - x i)))
    congr 1
    ext j
    rw [hL]
    by_cases h : j=i
    · subst j
      simp
    · simp [h]
  have hShift : deriv (fun t : ℝ ↦ (G ∘ L) (t-x i)) =
      (fun t : ℝ ↦ deriv (G ∘ L) (t-x i)) :=
    funext (deriv_comp_sub_const (G ∘ L) (x i))
  have hDeriv : iteratedDeriv 2 (G ∘ L) = deriv (deriv (G ∘ L)) := by
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  rw [hd,hShift,deriv_comp_sub_const,sub_self,← hDeriv,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hG 0 (by norm_num)]
  change iteratedFDeriv ℝ 2 G (L 0) (fun _ ↦ L 1) = _
  rw [iteratedFDeriv_two_apply,L.map_zero,hL]

set_option maxHeartbeats 1800000 in
theorem tendsto_crossoverConeCoordinateGaussian_generator {k : ℕ}
    (F : X[k] → ℝ) (hF : ContDiff ℝ 3 F) (hC : HasCompactSupport F) (x : X[k]) :
    Tendsto (fun T : ℝ ↦ ((∫ y, F y ∂Measure.pi (fun i ↦ gaussianReal (x i) T.toNNReal)) - F x)/T)
      (𝓝[>] (0:ℝ)) (𝓝 ((1/2:ℝ)*crossoverConeFlatLaplacian F x)) := by
  let U := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  let G (z : E[k]) := F (x + WithLp.ofLp z)
  have hG : ContDiff ℝ 3 G := hF.comp (contDiff_const.add U.toContinuousLinearMap.contDiff)
  have hGS : HasCompactSupport G := hC.comp_homeomorph (U.toHomeomorph.trans (Homeomorph.addLeft x))
  have hG₀ : G 0 = F x := by simp [G]
  let e (i : Fin k) := (PiLp.single 2 i 1 : E[k])
  let a : E[k] := WithLp.toLp 2 (fun i ↦ fderiv ℝ G 0 (e i))
  let Q : Matrix (Fin k) (Fin k) ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ G) 0 (e i) (e j)
  obtain ⟨C,hC₀,hR⟩ := exists_crossoverGaussianQuadraticRemainder G hG hGS
  have h := tendsto_crossoverGaussianEulerTest_generator G hG.continuous (G 0) a 0 Q hC₀ hR
  have hQ : Q.trace = crossoverConeFlatLaplacian F x :=
    (crossoverConeFlatLaplacian_eq_euclidean_hessianTrace F x hF).symm
  simp only [PiLp.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,hQ] at h
  have hS : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.2 ht
  refine (h.comp hS).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT₀ : 0 < T := hT
  rw [Function.comp_apply,Real.sq_sqrt hT₀.le,hG₀,
    ← map_crossoverConeCoordinateGaussian_from_standard hT₀ x,
    integral_map (measurable_crossoverConeGaussianAffine x (Real.sqrt T)).aemeasurable
      hF.continuous.aestronglyMeasurable]
  simp only [crossoverGaussianEulerVector,smul_zero,add_zero,G]

set_option maxHeartbeats 1800000 in
theorem tendsto_crossoverConeWeylChamberKernel_generator {k : ℕ} (f : X[k] → ℝ)
    (hf : ContDiff ℝ 3 f) (hS : HasCompactSupport f)
    (hSym : ∀ y (σ : Equiv.Perm (Fin k)), f (y ∘ σ) = f y)
    (x : CrossoverWeylChamber k) :
    Tendsto (fun T : ℝ ↦ ((∫ y : CrossoverWeylChamber k, f y.val ∂crossoverConeWeylChamberKernel k T x)
      - f x.val) / T) (𝓝[>] (0:ℝ))
      (𝓝 ((1/2:ℝ)*crossoverConeRadialLaplacian f x.val)) := by
  let F (y : X[k]) := crossoverConeWeylDenominator y * f y
  let d := crossoverConeWeylDenominator x.val
  let a := -ginibreWeylZeroEnergy k / 2
  let E (T : ℝ) := Real.exp (a*T)
  let H (T : ℝ) := ∫ y, F y ∂Measure.pi (fun i ↦ gaussianReal (x.val i) T.toNNReal)
  have hF : ContDiff ℝ 3 F := contDiff_crossoverConeWeylDenominator.mul hf
  have hFS : HasCompactSupport F := hS.mul_left
  obtain ⟨C,hB⟩ := hF.continuous.norm.bddAbove_range_of_hasCompactSupport hFS.norm
  have hBound (y : X[k]) : ‖F y‖ ≤ C := hB ⟨y,rfl⟩
  have hd : d ≠ 0 := (crossoverConeWeylDenominator_pos x.property).ne'
  have hG : Tendsto (fun T ↦ (H T - F x.val)/T) (𝓝[>] (0:ℝ))
      (𝓝 ((1/2:ℝ)*crossoverConeFlatLaplacian F x.val)) :=
    tendsto_crossoverConeCoordinateGaussian_generator F hF hFS x.val
  have hD : HasDerivAt E a 0 := by
    simpa [E] using (hasDerivAt_id (0:ℝ) |>.const_mul a).exp
  have hE : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [E] using hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hED : Tendsto (fun t ↦ (E t - 1)/t) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    have h₀ : E 0 = 1 := by simp [E]
    simpa only [zero_add,h₀,smul_eq_mul,div_eq_mul_inv,mul_comm] using hD.tendsto_slope_zero_right
  have hL := ((hE.div_const d).mul hG).add (hED.const_mul (f x.val))
  have hTarget : 1 / d * ((1/2:ℝ) * crossoverConeFlatLaplacian F x.val) + f x.val * a =
      (1/2:ℝ) * crossoverConeRadialLaplacian f x.val := by
    rw [crossoverConeRadialLaplacian_eq_conjugate f x.val (hf.of_le (by norm_num)).contDiffAt hd]
    change _ = (1/2:ℝ)*(crossoverConeFlatLaplacian F x.val/d-ginibreWeylZeroEnergy k*f x.val)
    unfold a
    ring
  rw [hTarget] at hL
  refine hL.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT₀ : 0 < T := hT
  rw [integral_crossoverConeWeylChamberKernel_eq_gaussian_transform hT₀ x f hf.continuous.measurable hSym hBound]
  change E T/d*((H T-F x.val)/T) + f x.val*((E T-1)/T) =
    (Real.exp (-T*ginibreWeylZeroEnergy k/2)/d*H T-f x.val)/T
  have hET : Real.exp (-T*ginibreWeylZeroEnergy k/2) = E T := by unfold E a; congr 1; ring
  have hFx : F x.val = d*f x.val := rfl
  rw [hET,hFx]
  field_simp [hd,hT₀.ne']
  ring

end NHBandPoisson
