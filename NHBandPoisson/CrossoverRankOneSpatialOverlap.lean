module

public import NHBandPoisson.CrossoverRankOneReferenceProfile
public import NHBandPoisson.CrossoverGaussianWindingPathLimit
public import NHBandPoisson.RingGridMassFourierReadout

/-! The finite normal overlap reads the positive and negative
exponentials of one complex prefix path. The normalization of
the positive mass cancels between the two spatial averages. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)
local notation "PC" => C(unitInterval, ℂ)

def crossoverComplexLogPath (x θ : P) : PC :=
  (⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ,ℂ)).comp x -
    ((⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ,ℂ)).comp θ) * ContinuousMap.const _ Complex.I

def crossoverComplexExpPath (f : PC) : PC :=
  (⟨Complex.exp,Complex.continuous_exp⟩ : C(ℂ,ℂ)).comp f

def crossoverSpatialOverlapReadout (M : P →L[ℝ] ℝ) (v : P×P) : ℂ :=
  let f := crossoverComplexLogPath v.1 v.2
  complexPathMean M (crossoverComplexExpPath f) * complexPathMean M (crossoverComplexExpPath (-f))

theorem continuous_crossoverComplexLogPath :
    Continuous (fun v : P×P ↦ crossoverComplexLogPath v.1 v.2) := by
  unfold crossoverComplexLogPath
  let h := (⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ,ℂ)).continuous_postcomp (X:=unitInterval)
  exact (h.comp continuous_fst).sub ((h.comp continuous_snd).mul_const _)

theorem continuous_crossoverComplexExpPath : Continuous crossoverComplexExpPath :=
  (⟨Complex.exp,Complex.continuous_exp⟩ : C(ℂ,ℂ)).continuous_postcomp

theorem continuous_crossoverSpatialOverlapReadout (M : P →L[ℝ] ℝ) :
    Continuous (crossoverSpatialOverlapReadout M) := by
  unfold crossoverSpatialOverlapReadout
  let h := (continuous_complexPathMean M).comp continuous_crossoverComplexExpPath
  exact (h.comp continuous_crossoverComplexLogPath).mul (h.comp continuous_crossoverComplexLogPath.neg)

theorem tendsto_complexPathMean_ringPathSiteMean_of_tendsto
    (L : ℕ → ℕ) (hL : ∀ n, 0<L n) (hLen : Tendsto L atTop atTop)
    {f : ℕ → PC} {g : PC} (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ complexPathMean (ringPathSiteMean (L n)) (f n)) atTop
      (𝓝 (complexPathMean unitIntervalPathMean g)) := by
  let R (u : PC) := (⟨Complex.re,Complex.continuous_re⟩ : C(ℂ,ℝ)).comp u
  let I (u : PC) := (⟨Complex.im,Complex.continuous_im⟩ : C(ℂ,ℝ)).comp u
  have hR : Continuous R := (⟨Complex.re,Complex.continuous_re⟩ : C(ℂ,ℝ)).continuous_postcomp
  have hI : Continuous I := (⟨Complex.im,Complex.continuous_im⟩ : C(ℂ,ℝ)).continuous_postcomp
  have h₁ := tendsto_ringPathSiteMean_of_tendsto L hL hLen ((hR.tendsto _).comp h)
  have h₂ := tendsto_ringPathSiteMean_of_tendsto L hL hLen ((hI.tendsto _).comp h)
  exact ((Complex.continuous_ofReal.tendsto _).comp h₁).add
    (((Complex.continuous_ofReal.tendsto _).comp h₂).mul_const Complex.I)

theorem tendsto_crossoverSpatialOverlapReadout_of_tendsto
    (L : ℕ → ℕ) (hL : ∀ n, 0<L n) (hLen : Tendsto L atTop atTop)
    {f : ℕ → P×P} {g : P×P} (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ crossoverSpatialOverlapReadout (ringPathSiteMean (L n)) (f n))
      atTop (𝓝 (crossoverSpatialOverlapReadout unitIntervalPathMean g)) := by
  have h₁ := (continuous_crossoverComplexLogPath.tendsto g).comp h
  have h₂ := (continuous_crossoverComplexExpPath.tendsto _).comp h₁
  have h₃ := (continuous_crossoverComplexExpPath.tendsto _).comp h₁.neg
  exact (tendsto_complexPathMean_ringPathSiteMean_of_tendsto L hL hLen h₂).mul
    (tendsto_complexPathMean_ringPathSiteMean_of_tendsto L hL hLen h₃)

theorem tendsto_probabilityMeasure_map_crossoverSpatialOverlapReadout
    (L : ℕ → ℕ) (hL : ∀ n, 0<L n) (hLen : Tendsto L atTop atTop)
    {ν : ℕ → ProbabilityMeasure (P×P)} {ν₀ : ProbabilityMeasure (P×P)}
    (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ (ν n).map (crossoverSpatialOverlapReadout (ringPathSiteMean (L n))))
      atTop (𝓝 (ν₀.map (crossoverSpatialOverlapReadout unitIntervalPathMean))) :=
  tendsto_probabilityMeasure_map_of_varying_readout hν
    (fun n ↦ crossoverSpatialOverlapReadout (ringPathSiteMean (L n)))
    (fun _ ↦ (continuous_crossoverSpatialOverlapReadout _).measurable)
    (crossoverSpatialOverlapReadout unitIntervalPathMean) (continuous_crossoverSpatialOverlapReadout _)
    (fun ψ hψ _ _ hf ↦
      tendsto_crossoverSpatialOverlapReadout_of_tendsto (L∘ψ) (fun n ↦ hL (ψ n)) (hLen.comp hψ) hf)

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem crossoverRankOneAngularScalar_eq_exp (y : J → ℝ) (i : J) :
    crossoverRankOneAngularScalar y i = Complex.exp (((cyclicPrefixValues y i:ℝ):ℂ)*Complex.I) := by
  have h : cyclicPrefixValues (Circle.expHom ∘ y) i=Circle.expHom (cyclicPrefixValues y i) := by
    unfold cyclicPrefixValues
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    split <;> simp_all
  rw [crossoverRankOneAngularScalar,h]
  exact Circle.coe_exp _

theorem crossoverRankOnePhysicalSpatialOverlap_eq_readout (b y : J → ℝ) (x θ : P)
    (hb : ∀ i, x (quadraticRingSiteTime i)=cyclicPrefixValues b i)
    (hy : ∀ i, θ (quadraticRingSiteTime i)=cyclicPrefixValues y i) :
    crossoverRankOnePhysicalSpatialOverlap b y =
      crossoverSpatialOverlapReadout (ringPathSiteMean (l+1)) (x,θ) := by
  let f := crossoverComplexLogPath x θ
  let Z := (∑ j, Real.exp (cyclicPrefixValues b j))/((l+1:ℕ):ℝ)
  have hZ₀ : 0<Z := by
    have hS : 0<∑ j, Real.exp (cyclicPrefixValues b j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨0,Finset.mem_univ _⟩
    unfold Z
    positivity
  have hZ : (Z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hZ₀.ne'
  have hF (i : J) : (crossoverRankOnePhysicalMass b i:ℂ)=
      Complex.exp ((cyclicPrefixValues b i:ℝ):ℂ)/(Z:ℂ) := by
    unfold crossoverRankOnePhysicalMass
    rw [Complex.ofReal_div,Complex.ofReal_exp]
  have h₁ (i : J) :
      (crossoverRankOnePhysicalMass b i:ℂ)*star (crossoverRankOneAngularScalar y i) =
        (Z:ℂ)⁻¹*crossoverComplexExpPath f (quadraticRingSiteTime i) := by
    rw [hF,crossoverRankOneAngularScalar_eq_exp]
    change _ * conj (Complex.exp _) =
      (Z:ℂ)⁻¹*Complex.exp ((x (quadraticRingSiteTime i):ℂ)-
        (θ (quadraticRingSiteTime i):ℂ)*Complex.I)
    rw [hb i,hy i,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
      sub_eq_add_neg,Complex.exp_add,div_eq_mul_inv]
    ring
  have h₂ (i : J) :
      ((crossoverRankOnePhysicalMass b i:ℂ)⁻¹)*crossoverRankOneAngularScalar y i =
        (Z:ℂ)*crossoverComplexExpPath (-f) (quadraticRingSiteTime i) := by
    rw [hF,crossoverRankOneAngularScalar_eq_exp,inv_div,div_eq_mul_inv,← Complex.exp_neg]
    change _ = (Z:ℂ)*Complex.exp (-((x (quadraticRingSiteTime i):ℂ)-
      (θ (quadraticRingSiteTime i):ℂ)*Complex.I))
    rw [hb i,hy i,neg_sub,sub_eq_add_neg,Complex.exp_add]
    ring
  unfold crossoverRankOnePhysicalSpatialOverlap crossoverSpatialOverlapReadout
  simp only [h₁,h₂,← Finset.mul_sum,complexPathMean_ringPathSiteMean_eq_sum,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [show crossoverComplexLogPath (x,θ).1 (x,θ).2=f from rfl,div_eq_mul_inv,div_eq_mul_inv]
  field_simp [hZ]


theorem norm_crossoverRankOnePhysicalSpatialOverlap_le (b y : J → ℝ) :
    ‖crossoverRankOnePhysicalSpatialOverlap b y‖≤crossoverRankOnePhysicalReciprocalJacobian b := by
  let F := crossoverRankOnePhysicalMass b
  let U := crossoverRankOneAngularScalar y
  let L := ((l+1:ℕ):ℝ)
  have hL : 0<L := by unfold L; positivity
  have hN (i : J) : ‖(F i:ℂ)‖=F i := by
    rw [Complex.norm_real,Real.norm_of_nonneg (crossoverRankOnePhysicalMass_pos b i).le]
  have hU (i : J) : ‖U i‖=1 := norm_crossoverRankOneAngularScalar y i
  have hF : ‖(∑ i, (F i:ℂ)*star (U i))/(L:ℂ)‖≤1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le]
    apply (div_le_iff₀ hL).mpr
    refine (norm_sum_le _ _).trans_eq ?_
    simp_rw [norm_mul,norm_star,hN,hU,mul_one]
    rw [sum_crossoverRankOnePhysicalMass,one_mul]
  have hR : ‖(∑ i, ((F i:ℂ)⁻¹)*U i)/(L:ℂ)‖≤crossoverRankOnePhysicalReciprocalJacobian b := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le]
    unfold crossoverRankOnePhysicalReciprocalJacobian
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans_eq ?_) hL.le
    simp_rw [norm_mul,norm_inv,hN,hU,mul_one]
    rfl
  change ‖((∑ i, (F i:ℂ)*star (U i))/(L:ℂ))*((∑ i, ((F i:ℂ)⁻¹)*U i)/(L:ℂ))‖≤_
  rw [norm_mul,← one_mul (crossoverRankOnePhysicalReciprocalJacobian b)]
  exact mul_le_mul hF hR (norm_nonneg _) zero_le_one

end NHBandPoisson
