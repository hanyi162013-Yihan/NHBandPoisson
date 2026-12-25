module

public import NHBandPoisson.CrossoverArcPrincipalPathTestLimit
public import NHBandPoisson.CrossoverArcZeroResponse
public import NHBandPoisson.CrossoverArcMarkedZeroReadout
public import NHBandPoisson.CrossoverRankOneMarkedWindingIntegral

/-! At the origin, the interval-marked cofactor law is the positive
rank-one Palm law restricted at its first insertion time. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

private theorem integral_arc_circle
    (f : ℝ→ℂ) (g : A→ℂ) (h : ∀ x∈Ioc (0:ℝ) 1, f x=g (x:A)) :
    (∫ x in (0:ℝ)..1,f x) = ∫ s,g s ∂H := by
  rw [intervalIntegral.integral_of_le zero_le_one,AddCircle.integral_haarAddCircle,
    inv_one,one_smul,← AddCircle.integral_preimage (1:ℝ) 0,zero_add]
  exact setIntegral_congr_fun measurableSet_Ioc h

private theorem crossoverArcBridgeResponse_zero_eq_integral
    (d : ℝ) (m : ℤ) (p : P×P) :
    crossoverArcBridgeResponse 0 0 d m p =
      ∫ s : A×A, crossoverArcIntervalMark d (crossoverRankOneMarkTime s.1)*
        crossoverRankOneOverlapTimeKernel (p.1,p.2+crossoverWindingPath m)
          (crossoverRankOneMarkTime s.1) (crossoverRankOneMarkTime s.2) ∂(H).prod H := by
  let F (x : ℝ) := crossoverArcIntervalMark d x*Complex.exp (-crossoverArcBridgePhaseOnLine m p x)
  let G (x : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m p x)
  let f (s : A) := crossoverArcIntervalMark d (crossoverRankOneMarkTime s)*
    Complex.exp (-crossoverArcBridgePhase m p (crossoverRankOneMarkTime s))
  let g (s : A) := Complex.exp (crossoverArcBridgePhase m p (crossoverRankOneMarkTime s))
  have hT (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) :
      projIcc (0:ℝ) 1 zero_le_one x = crossoverRankOneMarkTime (x:A) := by
    apply Subtype.ext
    rw [projIcc_of_mem _ (show x∈Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩)]
    exact (crossoverRankOneMarkTime_coe_of_mem_Ioc hx).symm
  have hf : (∫ x in (0:ℝ)..1,F x)=∫ s,f s ∂H := integral_arc_circle F f fun x hx ↦ by
    have hval := congrArg Subtype.val (hT x hx)
    rw [projIcc_of_mem _ (show x∈Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩)] at hval
    change x=((crossoverRankOneMarkTime (x:A)):ℝ) at hval
    unfold F f crossoverArcBridgePhaseOnLine
    rw [hT x hx]
    exact congrArg (fun y ↦ crossoverArcIntervalMark d y * _) hval
  have hg : (∫ x in (0:ℝ)..1,G x)=∫ s,g s ∂H := integral_arc_circle G g fun x hx ↦ by
    unfold G g crossoverArcBridgePhaseOnLine
    rw [hT x hx]
  have hC := continuous_crossoverArcBridgePhaseOnLine m p
  change crossoverArcBipartiteResponse 0 0 F G=_
  rw [crossoverArcBipartiteResponse_zero_eq_product F G
      (intervalIntegrable_crossoverArcIntervalMark_mul d _ (Complex.continuous_exp.comp hC.neg) 1)
      ((Complex.continuous_exp.comp hC).intervalIntegrable 0 1),hf,hg,← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun s ↦ ?_
  let u := crossoverRankOneMarkTime s.1
  let v := crossoverRankOneMarkTime s.2
  change (crossoverArcIntervalMark d u*Complex.exp (-crossoverArcBridgePhase m p u))*
      Complex.exp (crossoverArcBridgePhase m p v) =
    crossoverArcIntervalMark d u*crossoverRankOneOverlapTimeKernel
        (p.1,p.2+crossoverWindingPath m) u v
  rw [mul_assoc,crossoverRankOneOverlapTimeKernel,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 2
  change -crossoverArcBridgePhase m p u+crossoverArcBridgePhase m p v =
    ((p.1 u-p.1 v:ℝ):ℂ)+
       -(((p.2 u+2*Real.pi*(m:ℝ)*u.1)-(p.2 v+2*Real.pi*(m:ℝ)*v.1):ℝ):ℂ)*Complex.I
  unfold crossoverArcBridgePhase
  push_cast
  ring

theorem crossoverArcContinuumPathTestMoment_zero_eq_palm
    (T : ℝ≥0) (hT : 0 < T) (d : ℝ)
    (χ : P→ℂ) (hχ : Measurable χ) {M : ℝ} (hM : 0≤M) (hχM : ∀ f, ‖χ f‖≤M) :
    crossoverArcContinuumPathTestMoment T d 0 (fun f ↦ χ (unitIntervalNormalizedExponentialPath 1 f)) =
      ∫ p : P×(A×A), crossoverArcIntervalMark d (crossoverRankOneMarkTime p.2.1)*
        χ (crossoverRankOnePalmProfile T p)
        ∂((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T)) := by
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let ν := (H).prod H
  let N := unitIntervalNormalizedExponentialPath 1
  let b (s : A×A) := crossoverArcIntervalMark d (crossoverRankOneMarkTime s.1)
  let g (x : P×(A×A)) := b x.2*χ x.1
  let K (m : ℤ) (s : A×A) (p : P×P) :=
    crossoverRankOneWindingTimeKernel T m (fun f ↦ g (N f,s)) s p
  have hb : Measurable b := (measurable_crossoverArcIntervalMark d).comp
    (measurable_subtype_coe.comp (measurable_crossoverRankOneMarkTime.comp measurable_fst))
  have hg : Measurable g := (hb.comp measurable_snd).mul (hχ.comp measurable_fst)
  have hgM (x : P×(A×A)) : ‖g x‖≤M := by
    change ‖b x.2*χ x.1‖≤M
    rw [norm_mul]
    exact (mul_le_mul (norm_crossoverArcIntervalMark_le_one _ _) (hχM _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  suffices he : crossoverArcContinuumPathTestMoment T d 0 (fun f ↦ χ (N f)) =
      crossoverRankOneMarkedContinuumWindingIntegral T g by
    rw [he,crossoverRankOneMarkedContinuumWindingIntegral_eq T hT g hg hM hgM]
  unfold crossoverArcContinuumPathTestMoment crossoverRankOneMarkedContinuumWindingIntegral
  simp only [norm_zero,zero_pow (by decide : 2≠0),mul_zero,Complex.ofReal_zero,Complex.exp_zero,
    one_mul,map_zero]
  apply tsum_congr
  intro m
  let a := (crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m
  have ha : a=(-1:ℂ)^m*Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)) := by
    unfold a crossoverGaussianWindingWeight
    rw [mul_comm,Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hK : Measurable (Function.uncurry (K m)) := by
    have h₁ := measurable_crossoverRankOneWindingTimeKernel T m
      (g:=fun f ↦ χ (N f)) (hχ.comp (continuous_unitIntervalNormalizedExponentialPath 1).measurable)
    have h₂ : Measurable (fun x : (A×A)×(P×P) ↦ b x.1) := hb.comp measurable_fst
    convert h₂.mul h₁ using 1
    funext x
    simp only [K,Function.uncurry,Pi.mul_apply,crossoverRankOneWindingTimeKernel,g]
    ac_rfl
  have hD : Integrable (fun p : P×P ↦ crossoverGaussianWindingWeight T m*
      (M*Real.exp (2*‖p.1‖))) (μ.prod μ) :=
    (((integrable_exp_norm_crossoverBrownianBridgePathLaw (T:ℝ) 2).const_mul M).const_mul _).comp_fst μ
  have hKI : Integrable (Function.uncurry (K m)) (ν.prod (μ.prod μ)) :=
    (hD.comp_snd ν).mono' hK.aestronglyMeasurable (ae_of_all _ fun ⟨s,p⟩ ↦
      norm_crossoverRankOneWindingTimeKernel_le _ _ hM (fun f ↦ hgM (N f,s)) s p)
  change (∫ p, (-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
    (χ (N p.1)*crossoverArcBridgeResponse 0 0 d m p)) ∂μ.prod μ) =
      ∫ s,∫ p,K m s p ∂μ.prod μ ∂ν
  rw [integral_integral_swap hKI]
  apply integral_congr_ae
  refine ae_of_all _ fun p ↦ ?_
  change (-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
    (χ (N p.1)*crossoverArcBridgeResponse 0 0 d m p))=∫ s,K m s p ∂ν
  rw [← mul_assoc,← ha,crossoverArcBridgeResponse_zero_eq_integral,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun s ↦ by
    simp only [K, crossoverRankOneWindingTimeKernel, g, b, a]
    ac_rfl


def crossoverArcZeroMarkedWindingMoment (T : ℝ≥0) (g : ℝ→ℂ) (ψ : P→ℂ) : ℂ :=
  let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
  ∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m*
    ∫ p : P×P,ψ p.1*crossoverArcZeroMarkedPathReadout g
      (crossoverArcLogAngleFields (p.1,p.2+crossoverWindingPath m)) ∂μ

private theorem crossoverArcZeroMarkedPathReadout_eq_timeIntegral
    (g : ℝ→ℂ) (p : P×P) :
    crossoverArcZeroMarkedPathReadout g (crossoverArcLogAngleFields p)=
      ∫ s : A×A,(‖g (crossoverRankOneMarkTime s.1)‖^2:ℝ)*
        crossoverRankOneOverlapTimeKernel p (crossoverRankOneMarkTime s.1)
          (crossoverRankOneMarkTime s.2) ∂(H).prod H := by
  let f := crossoverArcLogAngleFields p
  let F (x : ℝ) := (‖g x‖^2:ℝ)*f.1 (projIcc 0 1 zero_le_one x)
  let G (x : ℝ) := f.2 (projIcc 0 1 zero_le_one x)
  let a (s : A) := (‖g (crossoverRankOneMarkTime s)‖^2:ℝ)*f.1 (crossoverRankOneMarkTime s)
  let b (s : A) := f.2 (crossoverRankOneMarkTime s)
  have ht (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) : (crossoverRankOneMarkTime (x:A):ℝ)=x :=
    crossoverRankOneMarkTime_coe_of_mem_Ioc hx
  have hAt (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) :
      projIcc (0:ℝ) 1 zero_le_one x=crossoverRankOneMarkTime (x:A) := by
    apply Subtype.ext
    rw [projIcc_of_mem _ (show x∈Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩)]
    exact (ht x hx).symm
  have hF : (∫ x in (0:ℝ)..1,F x)=∫ s,a s ∂H := integral_arc_circle F a fun x hx ↦ by
    unfold F a
    rw [hAt x hx,ht x hx]
  have hG : (∫ x in (0:ℝ)..1,G x)=∫ s,b s ∂H := integral_arc_circle G b fun x hx ↦ by
    unfold G b
    rw [hAt x hx]
  change (∫ x in (0:ℝ)..1,F x)*(∫ x in (0:ℝ)..1,G x)=_
  rw [hF,hG,← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun s ↦ ?_
  let u := crossoverRankOneMarkTime s.1
  let v := crossoverRankOneMarkTime s.2
  change ((‖g u‖^2:ℝ)*f.1 u)*f.2 v=(‖g u‖^2:ℝ)*crossoverRankOneOverlapTimeKernel p u v
  rw [mul_assoc]
  congr 1
  change Complex.exp (crossoverComplexLogPath p.1 p.2 u)*
    Complex.exp (-crossoverComplexLogPath p.1 p.2 v)=_
  rw [crossoverRankOneOverlapTimeKernel,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  change (p.1 u:ℂ)-(p.2 u:ℂ)*Complex.I-((p.1 v:ℂ)-(p.2 v:ℂ)*Complex.I)=_
  push_cast
  ring

theorem crossoverArcZeroMarkedWindingMoment_eq_palm
    (T : ℝ≥0) (hT : 0<T) (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (χ : P→ℂ) (hχ : Measurable χ) {M : ℝ} (hM : 0≤M) (hχM : ∀ f,‖χ f‖≤M) :
    crossoverArcZeroMarkedWindingMoment T g (fun f ↦ χ (unitIntervalNormalizedExponentialPath 1 f)) =
      ∫ p : P×(A×A), (‖g (crossoverRankOneMarkTime p.2.1)‖^2:ℝ)*
        χ (crossoverRankOnePalmProfile T p)
        ∂((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T)) := by
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let ν := (H).prod H
  let N := unitIntervalNormalizedExponentialPath 1
  let b (s : A×A) : ℂ := (‖g (crossoverRankOneMarkTime s.1)‖^2:ℝ)
  let F (x : P×(A×A)) := b x.2*χ x.1
  let K (m : ℤ) (s : A×A) (p : P×P) :=
    crossoverRankOneWindingTimeKernel T m (fun f ↦ F (N f,s)) s p
  have hb : Measurable b := Complex.continuous_ofReal.measurable.comp ((hg.comp
    (measurable_subtype_coe.comp (measurable_crossoverRankOneMarkTime.comp measurable_fst))).norm.pow_const 2)
  have hb₁ (s : A×A) : ‖b s‖≤1 := by
    change ‖((‖g (crossoverRankOneMarkTime s.1)‖^2:ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hg₁ _) 2).trans_eq (one_pow _)
  have hF : Measurable F := (hb.comp measurable_snd).mul (hχ.comp measurable_fst)
  have hFM (x : P×(A×A)) : ‖F x‖≤M := by
    change ‖b x.2*χ x.1‖≤M
    rw [norm_mul]
    exact (mul_le_mul (hb₁ _) (hχM _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  suffices he : crossoverArcZeroMarkedWindingMoment T g (fun f ↦ χ (N f)) =
      crossoverRankOneMarkedContinuumWindingIntegral T F by
    rw [he,crossoverRankOneMarkedContinuumWindingIntegral_eq T hT F hF hM hFM]
  unfold crossoverArcZeroMarkedWindingMoment crossoverRankOneMarkedContinuumWindingIntegral
  apply tsum_congr
  intro m
  have hK : Measurable (Function.uncurry (K m)) := by
    have h₁ := measurable_crossoverRankOneWindingTimeKernel T m
      (g:=fun f ↦ χ (N f)) (hχ.comp (continuous_unitIntervalNormalizedExponentialPath 1).measurable)
    have h₂ : Measurable (fun x : (A×A)×(P×P) ↦ b x.1) := hb.comp measurable_fst
    convert h₂.mul h₁ using 1
    funext x
    simp only [K,Function.uncurry,Pi.mul_apply,crossoverRankOneWindingTimeKernel,F]
    ac_rfl
  have hD : Integrable (fun p : P×P ↦ crossoverGaussianWindingWeight T m*
      (M*Real.exp (2*‖p.1‖))) (μ.prod μ) :=
    (((integrable_exp_norm_crossoverBrownianBridgePathLaw (T:ℝ) 2).const_mul M).const_mul _).comp_fst μ
  have hKI : Integrable (Function.uncurry (K m)) (ν.prod (μ.prod μ)) :=
    (hD.comp_snd ν).mono' hK.aestronglyMeasurable (ae_of_all _ fun ⟨s,p⟩ ↦
      norm_crossoverRankOneWindingTimeKernel_le _ _ hM (fun f ↦ hFM (N f,s)) s p)
  change (crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m*(∫ p,χ (N p.1)*
      crossoverArcZeroMarkedPathReadout g (crossoverArcLogAngleFields (p.1,p.2+crossoverWindingPath m))
      ∂μ.prod μ) = ∫ s,∫ p,K m s p ∂μ.prod μ ∂ν
  rw [integral_integral_swap hKI,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p ↦ ?_
  dsimp only
  rw [crossoverArcZeroMarkedPathReadout_eq_timeIntegral,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun s ↦ by
    simp only [K,crossoverRankOneWindingTimeKernel,F,b]
    ac_rfl

end NHBandPoisson
