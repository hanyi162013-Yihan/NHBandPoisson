module

public import NHBandPoisson.PlanarVagueMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Laplace-functional convergence implies weak convergence in the vague
topology. The Laplace coordinates take values in a compact cube, where
their linear span approximates continuous tests. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarVagueMeasure

noncomputable section

private abbrev LaplaceCube := PlanarLaplaceTest → Set.Icc (0:ℝ) 1

private def compactLaplaceRange : Set LaplaceCube := closure (range laplace)

private instance : CompactSpace compactLaplaceRange :=
  isCompact_iff_compactSpace.mp (isClosed_closure.isCompact)

private def compactLaplace (μ : PlanarVagueMeasure) : compactLaplaceRange :=
  ⟨laplace μ,subset_closure (mem_range_self μ)⟩

private theorem continuous_compactLaplace : Continuous compactLaplace :=
  continuous_laplace.subtype_mk _

private theorem isInducing_compactLaplace : IsInducing compactLaplace := by
  exact (IsInducing.of_comp_iff (f:=compactLaplace) IsInducing.subtypeVal).mp isInducing_laplace

private def laplaceCoordinate (f : PlanarLaplaceTest) : C(compactLaplaceRange, ℝ) :=
  ⟨fun p ↦ (p.val f : ℝ),continuous_subtype_val.comp ((continuous_apply f).comp continuous_subtype_val)⟩

private theorem continuousMap_eq_on_compactLaplace {f g : C(compactLaplaceRange, ℝ)}
    (h : ∀ μ, f (compactLaplace μ)=g (compactLaplace μ)) : f=g := by
  let S := {p : compactLaplaceRange | f p=g p}
  have hS : IsClosed S := isClosed_eq f.continuous g.continuous
  have hd : DenseRange compactLaplace := by
    exact ((denseRange_inclusion_iff (subset_closure (s:=range laplace))).mpr subset_rfl).comp
      (rangeFactorization_surjective (f:=laplace)).denseRange (continuous_inclusion subset_closure)
  have hAll := closure_minimal (show range compactLaplace⊆S from fun _ hp ↦ by
    rcases hp with ⟨μ,rfl⟩
    exact h μ) hS
  rw [hd.closure_range] at hAll
  ext p
  exact hAll (mem_univ p)

private theorem laplaceCoordinate_zero : laplaceCoordinate 0=1 := by
  apply continuousMap_eq_on_compactLaplace
  exact laplace_zero

private theorem laplaceCoordinate_add (f g : PlanarLaplaceTest) :
    laplaceCoordinate (f+g)=laplaceCoordinate f*laplaceCoordinate g := by
  apply continuousMap_eq_on_compactLaplace
  exact fun μ ↦ laplace_add μ f g

private def laplaceAlgebra : Subalgebra ℝ C(compactLaplaceRange, ℝ) where
  carrier := Submodule.span ℝ (range laplaceCoordinate)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := laplaceCoordinate_zero ▸ Submodule.subset_span (mem_range_self 0)
  mul_mem' := by
    intro f g hf hg
    refine Submodule.span_induction₂ (p:=fun a b _ _ ↦
      a*b∈Submodule.span ℝ (range laplaceCoordinate)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
    · rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
      rw [← laplaceCoordinate_add]
      exact Submodule.subset_span (mem_range_self _)
    · intro a ha
      rw [zero_mul]
      exact Submodule.zero_mem _
    · intro a ha
      rw [mul_zero]
      exact Submodule.zero_mem _
    · intro a b c ha hb hc hab hbc
      rw [add_mul]
      exact Submodule.add_mem _ hab hbc
    · intro a b c ha hb hc hab hac
      rw [mul_add]
      exact Submodule.add_mem _ hab hac
    · intro r a b ha hb hab
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r hab
    · intro r a b ha hb hab
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hab
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one,← laplaceCoordinate_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

private theorem laplaceAlgebra_separatesPoints : laplaceAlgebra.SeparatesPoints := by
  intro x y h
  obtain ⟨f,hf⟩ : ∃ f, (x.val f : ℝ)≠(y.val f : ℝ) := by
    by_contra! h'
    exact h (Subtype.ext (funext (fun f ↦ Subtype.ext (h' f))))
  exact ⟨laplaceCoordinate f,⟨laplaceCoordinate f,Submodule.subset_span (mem_range_self f),rfl⟩,hf⟩

private theorem integrable_compactLaplace (μ : ProbabilityMeasure PlanarVagueMeasure)
    (f : C(compactLaplaceRange, ℝ)) : Integrable (fun p ↦ f (compactLaplace p)) μ :=
  Integrable.of_bound (f.continuous.comp continuous_compactLaplace).aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun x ↦ f.norm_coe_le_norm (compactLaplace x))

private theorem abs_integral_compactLaplace_sub_le (μ : ProbabilityMeasure PlanarVagueMeasure)
    (f g : C(compactLaplaceRange, ℝ)) :
    |(∫ p,f (compactLaplace p) ∂μ)-(∫ p,g (compactLaplace p) ∂μ)|≤‖f-g‖ := by
  rw [← integral_sub (integrable_compactLaplace μ f) (integrable_compactLaplace μ g),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (integrable_compactLaplace μ (f-g)).norm (integrable_const ‖f-g‖)
    (fun p ↦ (f-g).norm_coe_le_norm _)).trans_eq ?_
  simp

private theorem tendsto_integral_compactLaplace
    {μ : ProbabilityMeasure PlanarVagueMeasure} {μs : ℕ → ProbabilityMeasure PlanarVagueMeasure}
    (h : ∀ f : PlanarLaplaceTest, Tendsto (fun n ↦ ∫ p,(laplace p f : ℝ) ∂μs n)
      atTop (𝓝 (∫ p,(laplace p f : ℝ) ∂μ))) (f : C(compactLaplaceRange, ℝ)) :
    Tendsto (fun n ↦ ∫ p,f (compactLaplace p) ∂μs n) atTop (𝓝 (∫ p,f (compactLaplace p) ∂μ)) := by
  have hSpan (g : C(compactLaplaceRange, ℝ)) (hg : g∈laplaceAlgebra) :
      Tendsto (fun n ↦ ∫ p,g (compactLaplace p) ∂μs n)
        atTop (𝓝 (∫ p,g (compactLaplace p) ∂μ)) := by
    change g∈Submodule.span ℝ (range laplaceCoordinate) at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q,rfl⟩ := hg
      exact h q
    | zero => simp
    | add a b ha hb h₁ h₂ =>
      have hAdd (ν : ProbabilityMeasure PlanarVagueMeasure) :
          (∫ p,(a+b) (compactLaplace p) ∂ν)=(∫ p,a (compactLaplace p) ∂ν)+∫ p,b (compactLaplace p) ∂ν :=
        integral_add (integrable_compactLaplace ν a) (integrable_compactLaplace ν b)
      simp_rw [hAdd]
      exact h₁.add h₂
    | smul r a ha h₁ =>
      have hMul (ν : ProbabilityMeasure PlanarVagueMeasure) :
          (∫ p,(r • a) (compactLaplace p) ∂ν)=r*(∫ p,a (compactLaplace p) ∂ν) :=
        integral_const_mul _ _
      simp_rw [hMul]
      exact h₁.const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨⟨g,hg⟩,hfg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    laplaceAlgebra laplaceAlgebra_separatesPoints f (ε/3) (by positivity)
  change ‖g-f‖<ε/3 at hfg
  filter_upwards [(Metric.tendsto_nhds.mp (hSpan g hg)) (ε/3) (by positivity)] with n hn
  have h₁ := abs_integral_compactLaplace_sub_le (μs n) f g
  have h₂ := abs_integral_compactLaplace_sub_le μ f g
  rw [Real.dist_eq] at hn ⊢
  rw [norm_sub_rev] at hfg
  let A := ∫ p,f (compactLaplace p) ∂μs n
  let B := ∫ p,g (compactLaplace p) ∂μs n
  let C := ∫ p,g (compactLaplace p) ∂μ
  let D := ∫ p,f (compactLaplace p) ∂μ
  change |A-D|<ε
  change |B-C|<ε/3 at hn
  change |A-B|≤‖f-g‖ at h₁
  change |D-C|≤‖f-g‖ at h₂
  have hBound : |A-D|≤|A-B|+(|B-C|+|D-C|) := by
    calc
      _≤|A-B|+|B-D| := abs_sub_le _ _ _
      _≤|A-B|+(|B-C|+|C-D|) := add_le_add_right (abs_sub_le _ _ _) _
      _=_ := by rw [abs_sub_comm C D]
  linarith only [hn,h₁,h₂,hfg,hBound]

/-- Laplace convergence to a law that is inner regular on open sets gives
weak convergence on the space of locally finite measures. -/
theorem tendsto_of_laplace
    {μ : ProbabilityMeasure PlanarVagueMeasure} {μs : ℕ → ProbabilityMeasure PlanarVagueMeasure}
    (hμ : (μ : Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : PlanarLaplaceTest, Tendsto (fun n ↦ ∫ p,(laplace p f : ℝ) ∂μs n)
      atTop (𝓝 (∫ p,(laplace p f : ℝ) ∂μ))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro U hU
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨K,hKU,hK,hrK⟩ := hμ hU r hr
  have hEmb : IsEmbedding compactLaplace :=
    ⟨isInducing_compactLaplace,fun _ _ h ↦ injective_laplace (congrArg Subtype.val h)⟩
  have : T2Space PlanarVagueMeasure := hEmb.t2Space
  obtain ⟨V,hV,rfl⟩ := isInducing_compactLaplace.isOpen_iff.mp hU
  have hS : IsClosed (compactLaplace '' K) := (hK.image continuous_compactLaplace).isClosed
  have hDis : Disjoint Vᶜ (compactLaplace '' K) := disjoint_left.mpr fun _ hv ⟨p,hp,he⟩ ↦
    hv (he ▸ hKU hp)
  obtain ⟨f,hf₀,hf₁,hfb⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hS hDis
  let g (p : PlanarVagueMeasure) := ENNReal.ofReal (f (compactLaplace p))
  have hInt (ν : ProbabilityMeasure PlanarVagueMeasure) :
      (∫⁻ p,g p ∂ν)=ENNReal.ofReal (∫ p,f (compactLaplace p) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_compactLaplace ν f)
      (Eventually.of_forall fun p ↦ (hfb _).1)).symm
  have hKle : (μ : Measure PlanarVagueMeasure) K≤∫⁻ p,g p ∂μ := by
    rw [← lintegral_indicator_one hK.isClosed.measurableSet]
    apply lintegral_mono
    intro p
    by_cases hp : p∈K
    · rw [Set.indicator_of_mem hp]
      change 1≤ENNReal.ofReal (f (compactLaplace p))
      rw [show f (compactLaplace p)=1 from hf₁ (mem_image_of_mem _ hp),ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
  have hUle (n : ℕ) : (∫⁻ p,g p ∂μs n)≤(μs n : Measure PlanarVagueMeasure) (compactLaplace ⁻¹' V) := by
    rw [← lintegral_indicator_one ((hV.preimage continuous_compactLaplace).measurableSet)]
    apply lintegral_mono
    intro p
    by_cases hp : compactLaplace p∈V
    · have hp' : p∈compactLaplace ⁻¹' V := hp
      rw [Set.indicator_of_mem hp']
      change ENNReal.ofReal (f (compactLaplace p))≤1
      exact (ENNReal.ofReal_le_ofReal (hfb _).2).trans_eq ENNReal.ofReal_one
    · have hp' : p∉compactLaplace ⁻¹' V := hp
      rw [Set.indicator_of_notMem hp']
      simp [g,show f (compactLaplace p)=0 from hf₀ hp]
  have hT : Tendsto (fun n ↦ ∫⁻ p,g p ∂μs n) atTop (𝓝 (∫⁻ p,g p ∂μ)) := by
    simp_rw [hInt]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_integral_compactLaplace h f)
  obtain ⟨t,hrt,htK⟩ := exists_between hrK
  refine hrt.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [(tendsto_order.mp hT).1 t (htK.trans_le hKle)] with n hn
  exact hn.le.trans (hUle n)

end

end NHBandPoisson.PlanarVagueMeasure
