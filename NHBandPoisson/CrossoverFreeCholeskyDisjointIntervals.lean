module

public import NHBandPoisson.CrossoverFreeCholeskyRebaseLaw
public import NHBandPoisson.CrossoverCholeskyDiagonalSplit
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! The free Cholesky process has independent left-translated
increments on disjoint intervals, with the shorter-time free laws. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => X[k]×P

private theorem measure_map_prod_interchange {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    ((a.prod b).prod (c.prod d)).map (fun p : (A×B)×(C×D) ↦ ((p.1.1,p.2.1),(p.1.2,p.2.2)))=
      (a.prod c).prod (b.prod d) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (MeasurePreserving.id a).prod ((measurePreserving_prodAssoc b c d).symm)
  have h₃ := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d))
  have h₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))).map_eq

private theorem measure_bind_parallelComp_prod {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) [SFinite μ] (ν : Measure B) [SFinite ν]
    (K : Kernel A C) [IsSFiniteKernel K] (L : Kernel B D) [IsSFiniteKernel L] :
    (μ.prod ν).bind (K ∥ₖ L)=(μ.bind K).prod (ν.bind L) := by
  rw [Measure.prod_comp_right,Measure.prod_comp_left,Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp,Kernel.id_comp,Kernel.comp_id]

private theorem crossoverCholeskyStateRebase_rankOne (a : unitInterval) (φ : C(unitInterval,unitInterval)) (f : P) :
    crossoverCholeskyStateRebase 1 a φ (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)=
      (crossoverRankOneLogVector (crossoverRebasedIntervalPath a φ f),
        crossoverRankOnePositivePath (crossoverRebasedIntervalPath a φ f)) := by
  let x : X[1] := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
  let J (t : unitInterval) : M[1] := crossoverPositiveShearPathWeight 1 (x,t)
  have hJ (t : unitInterval) : J t=(Real.exp (f t):ℂ) • (1:M[1]) := by
    ext i j
    have h : i=j := Subsingleton.elim _ _
    subst j
    simp only [J,crossoverPositiveShearPathWeight,lt_irrefl,ite_false,ite_true,
      Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rfl
  refine Prod.ext (ContinuousMap.ext (fun _ ↦ rfl)) (ContinuousMap.ext fun t ↦ ?_)
  change (J a)⁻¹*J (φ t)=_
  have hEnd : (crossoverRankOnePositivePath (crossoverRebasedIntervalPath a φ f) t : M[1])=
      (Real.exp (f (φ t)-f a):ℂ) • (1:M[1]) := by
    ext i j
    have h : i=j := Subsingleton.elim _ _
    subst j
    rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rfl
  have hUnit : IsUnit (J a).det := isUnit_det_crossoverPositiveShearPathWeight 1 (x,a)
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr hUnit).mul_left_cancel
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hUnit,Matrix.one_mul,hEnd,hJ a,hJ (φ t),
    Matrix.smul_mul,Matrix.one_mul,smul_smul,← Complex.ofReal_mul,← Real.exp_add]
  rw [show f a+(f (φ t)-f a)=f (φ t) by ring]

theorem crossoverFreeCholeskyState_disjoint_affine_rebase {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ)
    (a b c d : unitInterval) (hab : a<b) (hcd : c<d) (hbc : b≤c) :
    let φ := crossoverAffineTime a b hab.le
    let ψ := crossoverAffineTime c d hcd.le
    let h₁ : 0<T*((b:ℝ)-(a:ℝ)) := mul_pos hT (sub_pos.mpr hab)
    let h₂ : 0<T*((d:ℝ)-(c:ℝ)) := mul_pos hT (sub_pos.mpr hcd)
    (crossoverFreeCholeskyState hT v k).map (fun x ↦
      (crossoverCholeskyStateRebase (k+1) a φ x,crossoverCholeskyStateRebase (k+1) c ψ x))=
      (crossoverFreeCholeskyState h₁ v k).prod (crossoverFreeCholeskyState h₂ v k) := by
  intro φ ψ h₁ h₂
  let t₁ := T*((b:ℝ)-(a:ℝ))
  let t₂ := T*((d:ℝ)-(c:ℝ))
  let A (j : ℕ) := crossoverCholeskyStateRebase j a φ
  let B (j : ℕ) := crossoverCholeskyStateRebase j c ψ
  let L : P →L[ℝ] P := crossoverRebasedIntervalPath a φ
  let R : P →L[ℝ] P := crossoverRebasedIntervalPath c ψ
  have hA (j : ℕ) : Measurable (A j) := (continuous_crossoverCholeskyStateRebase j a φ).measurable
  have hB (j : ℕ) : Measurable (B j) := (continuous_crossoverCholeskyStateRebase j c ψ).measurable
  induction k with
  | zero =>
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    let J (f : P) := (L f,R f)
    let G (x : X[1]) := (A 1 x,B 1 x)
    have hF : Measurable F := (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    have hG : Measurable G := (hA 1).prodMk (hB 1)
    have hJ : Measurable J := L.continuous.measurable.prodMk R.continuous.measurable
    have hEq : G ∘ F=Prod.map F F ∘ J := by
      funext f
      exact Prod.ext (crossoverCholeskyStateRebase_rankOne a φ f) (crossoverCholeskyStateRebase_rankOne c ψ f)
    have hD : (crossoverCholeskyDiagonalFreePathLaw T (v 0):Measure P).map J=
        (crossoverCholeskyDiagonalFreePathLaw t₁ (v 0):Measure P).prod
          (crossoverCholeskyDiagonalFreePathLaw t₂ (v 0):Measure P) := by
      simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
        congrArg (fun p : ProbabilityMeasure (P×P) ↦ (p:Measure (P×P)))
          (crossoverCholeskyDiagonalFreePathLaw_disjoint_affine_restriction hT.le (v 0) a b c d hab.le hcd.le hbc)
    apply ProbabilityMeasure.toMeasure_injective
    change (((crossoverCholeskyDiagonalFreePathLaw T (v 0)).map F).map G:Measure (X[1]×X[1]))=
      ((((crossoverCholeskyDiagonalFreePathLaw t₁ (v 0)).map F).prod
        ((crossoverCholeskyDiagonalFreePathLaw t₂ (v 0)).map F)):Measure (X[1]×X[1]))
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    rw [Measure.map_map hG hF,hEq,← Measure.map_map (hF.prodMap hF) hJ,hD,Measure.map_prod_map _ _ hF hF]
  | succ k ih =>
    let j := k+1
    let X₀ := (crossoverFreeCholeskyState hT v k:Measure X[j])
    let X₁ := (crossoverFreeCholeskyState h₁ v k:Measure X[j])
    let X₂ := (crossoverFreeCholeskyState h₂ v k:Measure X[j])
    let D₀ := (crossoverCholeskyDiagonalFreePathLaw T (v j):Measure P)
    let D₁ := (crossoverCholeskyDiagonalFreePathLaw t₁ (v j):Measure P)
    let D₂ := (crossoverCholeskyDiagonalFreePathLaw t₂ (v j):Measure P)
    let K₀ := crossoverFreeCholeskyRowKernel j hT
    let K₁ := crossoverFreeCholeskyRowKernel j h₁
    let K₂ := crossoverFreeCholeskyRowKernel j h₂
    let G (x : X[j+1]) := (A (j+1) x,B (j+1) x)
    let H (x : X[j]) := (A j x,B j x)
    let J (f : P) := (L f,R f)
    let Q (p : Z[j]) := ((A j p.1,L p.2),(B j p.1,R p.2))
    let I (p : (X[j]×X[j])×(P×P)) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
    have hG : Measurable G := (hA _).prodMk (hB _)
    have hH : Measurable H := (hA _).prodMk (hB _)
    have hJ : Measurable J := L.continuous.measurable.prodMk R.continuous.measurable
    have hQ : Measurable Q := ((hA _).comp measurable_fst |>.prodMk (L.continuous.measurable.comp measurable_snd)).prodMk
      ((hB _).comp measurable_fst |>.prodMk (R.continuous.measurable.comp measurable_snd))
    have hI : Measurable I := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
    have hX : X₀.map H=X₁.prod X₂ := by
      simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
        congrArg (fun p : ProbabilityMeasure (X[j]×X[j]) ↦ (p:Measure (X[j]×X[j]))) ih
    have hD : D₀.map J=D₁.prod D₂ := by
      simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
        congrArg (fun p : ProbabilityMeasure (P×P) ↦ (p:Measure (P×P)))
          (crossoverCholeskyDiagonalFreePathLaw_disjoint_affine_restriction hT.le (v j) a b c d hab.le hcd.le hbc)
    have hBase : (X₀.prod D₀).map Q=(X₁.prod D₁).prod (X₂.prod D₂) := by
      change (X₀.prod D₀).map (I ∘ Prod.map H J)=_
      rw [← Measure.map_map hI (hH.prodMap hJ),← Measure.map_prod_map _ _ hH hJ,hX,hD]
      exact measure_map_prod_interchange X₁ X₂ D₁ D₂
    have hSupport : ∀ᵐ p ∂X₀.prod D₀,∀ t,crossoverPositiveShearPathWeight j (p.1,t)=p.1.2 t := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst (measurableSet_crossoverCholeskyState_fixed j))).mpr
      exact (ae_crossoverFreeCholeskyState_fixed hT v k).mono fun _ hx ↦ ae_of_all _ fun _ ↦ hx
    have hRow : (fun p ↦ (K₀ p).map G)=ᵐ[X₀.prod D₀] fun p ↦ (K₁ ∥ₖ K₂) (Q p) := by
      filter_upwards [hSupport] with p hp
      rw [Kernel.parallelComp_apply]
      exact map_crossoverFreeCholeskyRowKernel_disjoint_affine_rebase j hT a b c d hab hcd hbc p.1 p.2 hp
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    change ((crossoverFreeCholeskyRankStep j hT (v j) (crossoverFreeCholeskyState hT v k):Measure X[j+1])).map G=
      (crossoverFreeCholeskyRankStep j h₁ (v j) (crossoverFreeCholeskyState h₁ v k):Measure X[j+1]).prod
        (crossoverFreeCholeskyRankStep j h₂ (v j) (crossoverFreeCholeskyState h₂ v k):Measure X[j+1])
    simp only [crossoverFreeCholeskyRankStep_eq_rowKernel,ProbabilityMeasure.toMeasure_prod]
    change ((X₀.prod D₀).bind K₀).map G=((X₁.prod D₁).bind K₁).prod ((X₂.prod D₂).bind K₂)
    rw [Measure.map_bind K₀.measurable.aemeasurable hG.aemeasurable,Measure.bind_congr_right hRow,
      ← Measure.bind_map hQ.aemeasurable (K₁ ∥ₖ K₂).measurable.aemeasurable,hBase]
    exact measure_bind_parallelComp_prod _ _ K₁ K₂

end NHBandPoisson
