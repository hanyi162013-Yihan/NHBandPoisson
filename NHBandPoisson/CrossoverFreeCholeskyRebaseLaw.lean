module

public import NHBandPoisson.CrossoverCholeskyRebasedExtension
public import NHBandPoisson.CrossoverFreeCholeskyRowKernel

/-! The free Cholesky law is supported on positive diagonal lower
triangular paths. Its conditional row law respects restriction and
translation on disjoint intervals. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "Z[" k "]" => X[k]×P

theorem measurableSet_crossoverCholeskyState_fixed (k : ℕ) :
    MeasurableSet {x : X[k] | ∀ t,crossoverPositiveShearPathWeight k (x,t)=x.2 t} := by
  apply IsClosed.measurableSet
  rw [show {x : X[k] | ∀ t,crossoverPositiveShearPathWeight k (x,t)=x.2 t}=
      ⋂ t : unitInterval,{x : X[k] | crossoverPositiveShearPathWeight k (x,t)=x.2 t} by ext; simp]
  apply isClosed_iInter
  intro t
  exact isClosed_eq ((continuous_crossoverPositiveShearPathWeight k).comp
    (continuous_id.prodMk continuous_const)) ((continuous_eval_const t).comp continuous_snd)

theorem ae_crossoverFreeCholeskyState_fixed {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    ∀ᵐ x ∂(crossoverFreeCholeskyState hT v k:Measure X[k+1]),
      ∀ t,crossoverPositiveShearPathWeight (k+1) (x,t)=x.2 t := by
  induction k with
  | zero =>
    let F (b : P) := (crossoverRankOneLogVector b,crossoverRankOnePositivePath b)
    have hF := (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    change ∀ᵐ x ∂((crossoverCholeskyDiagonalFreePathLaw T (v 0)).map F:Measure X[1]),
      ∀ t,crossoverPositiveShearPathWeight 1 (x,t)=x.2 t
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hF.aemeasurable (measurableSet_crossoverCholeskyState_fixed 1)).mpr
    refine ae_of_all _ (fun b t ↦ ?_)
    ext i j
    have h : i=j := Subsingleton.elim _ _
    subst j
    simp only [crossoverPositiveShearPathWeight,lt_irrefl,ite_false,ite_true]
    rfl
  | succ k ih =>
    let j := k+1
    let μ := crossoverFreeCholeskyState hT v k
    let D := crossoverCholeskyDiagonalFreePathLaw T (v j)
    let K := crossoverFreeCholeskyRowKernel j hT
    let S := {x : X[j+1] | ∀ t,crossoverPositiveShearPathWeight (j+1) (x,t)=x.2 t}
    have hS : MeasurableSet S := measurableSet_crossoverCholeskyState_fixed (j+1)
    have hProd : ∀ᵐ p ∂(μ.prod D:Measure Z[j]),∀ t,crossoverPositiveShearPathWeight j (p.1,t)=p.1.2 t := by
      rw [ProbabilityMeasure.toMeasure_prod]
      exact (Measure.ae_prod_iff_ae_ae (measurable_fst (measurableSet_crossoverCholeskyState_fixed j))).mpr
        (ih.mono fun _ hx ↦ ae_of_all _ fun _ ↦ hx)
    change ∀ᵐ x ∂(crossoverFreeCholeskyRankStep j hT (v j) μ:Measure X[j+1]),x∈S
    rw [crossoverFreeCholeskyRankStep_eq_rowKernel]
    apply ae_iff.mpr
    change ((μ.prod D:Measure Z[j]).bind K) Sᶜ=0
    rw [Measure.bind_apply hS.compl K.measurable.aemeasurable]
    apply (lintegral_eq_zero_iff' ((Measure.measurable_coe hS.compl).comp K.measurable).aemeasurable).mpr
    filter_upwards [hProd] with p hp
    change K p Sᶜ=0
    unfold K
    rw [crossoverFreeCholeskyRowKernel_apply]
    have hE : Measurable (fun z : V[j] ↦ crossoverQuadraticStateExtend j (p,z)) :=
      (continuous_crossoverQuadraticStateExtend j).measurable.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hE hS.compl]
    have hEmpty : (fun z : V[j] ↦ crossoverQuadraticStateExtend j (p,z)) ⁻¹' Sᶜ=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hz (fun t ↦ crossoverPositiveShearPathWeight_extend_fixed j p.1 p.2 z t (hp t))
    rw [hEmpty,measure_empty]

theorem map_crossoverFreeCholeskyRowKernel_disjoint_affine_rebase (k : ℕ) {T : ℝ} (hT : 0<T)
    (a b c d : unitInterval) (hab : a<b) (hcd : c<d) (hbc : b≤c) (x : X[k]) (v : P)
    (hx : ∀ t,crossoverPositiveShearPathWeight k (x,t)=x.2 t) :
    let φ := crossoverAffineTime a b hab.le
    let ψ := crossoverAffineTime c d hcd.le
    let h₁ : 0<T*((b:ℝ)-(a:ℝ)) := mul_pos hT (sub_pos.mpr hab)
    let h₂ : 0<T*((d:ℝ)-(c:ℝ)) := mul_pos hT (sub_pos.mpr hcd)
    (crossoverFreeCholeskyRowKernel k hT (x,v)).map (fun f ↦
        (crossoverCholeskyStateRebase (k+1) a φ f,crossoverCholeskyStateRebase (k+1) c ψ f))=
      (crossoverFreeCholeskyRowKernel k h₁ (crossoverCholeskyStateRebase k a φ x,crossoverRebasedIntervalPath a φ v)).prod
      (crossoverFreeCholeskyRowKernel k h₂ (crossoverCholeskyStateRebase k c ψ x,crossoverRebasedIntervalPath c ψ v)) := by
  intro φ ψ h₁ h₂
  let C₁ := (Real.exp (-v a):ℂ) • crossoverPositiveShearPathWeight k (x,a)
  let C₂ := (Real.exp (-v c):ℂ) • crossoverPositiveShearPathWeight k (x,c)
  let μ := (crossoverFreeCholeskyShearFiber k hT (x,v):Measure V[k])
  let p : Z[k] := (crossoverCholeskyStateRebase k a φ x,crossoverRebasedIntervalPath a φ v)
  let q : Z[k] := (crossoverCholeskyStateRebase k c ψ x,crossoverRebasedIntervalPath c ψ v)
  let F (z : V[k]) := crossoverQuadraticStateExtend k ((x,v),z)
  let L (z : V[k]) := crossoverQuadraticStateExtend k (p,z)
  let R (z : V[k]) := crossoverQuadraticStateExtend k (q,z)
  let G (f : X[k+1]) := (crossoverCholeskyStateRebase (k+1) a φ f,crossoverCholeskyStateRebase (k+1) c ψ f)
  let H (z : V[k]) := (crossoverShearRightTransport C₁ (crossoverRebasedIntervalPath a φ z),
    crossoverShearRightTransport C₂ (crossoverRebasedIntervalPath c ψ z))
  have hE : ∀ z : Z[k],Measurable (fun f : V[k] ↦ crossoverQuadraticStateExtend k (z,f)) :=
    fun _ ↦ (continuous_crossoverQuadraticStateExtend k).measurable.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := ((continuous_crossoverCholeskyStateRebase (k+1) a φ).prodMk
    (continuous_crossoverCholeskyStateRebase (k+1) c ψ)).measurable
  have hH : Measurable H := ((continuous_crossoverShearRightTransport C₁).comp
    (crossoverRebasedIntervalPath a φ).continuous).measurable.prodMk
      (((continuous_crossoverShearRightTransport C₂).comp
        (crossoverRebasedIntervalPath c ψ).continuous).measurable)
  have hEq : G ∘ F = Prod.map L R ∘ H := by
    funext z
    have h₁' : C₁=(Real.exp (-v a):ℂ) • (x.2 a:M[k]) := congrArg (fun J : M[k] ↦ (Real.exp (-v a):ℂ) • J) (hx a)
    have h₂' : C₂=(Real.exp (-v c):ℂ) • (x.2 c:M[k]) := congrArg (fun J : M[k] ↦ (Real.exp (-v c):ℂ) • J) (hx c)
    refine Prod.ext ?_ ?_
    · change crossoverCholeskyStateRebase (k+1) a φ (F z)=
        L (crossoverShearRightTransport C₁ (crossoverRebasedIntervalPath a φ z))
      rw [h₁']
      exact crossoverCholeskyStateRebase_extend k a φ x hx v z
    · change crossoverCholeskyStateRebase (k+1) c ψ (F z)=
        R (crossoverShearRightTransport C₂ (crossoverRebasedIntervalPath c ψ z))
      rw [h₂']
      exact crossoverCholeskyStateRebase_extend k c ψ x hx v z
  have hm : μ.map H=(crossoverFreeCholeskyShearFiber k h₁ p:Measure V[k]).prod
      (crossoverFreeCholeskyShearFiber k h₂ q:Measure V[k]) := by
    simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
      congrArg (fun r : ProbabilityMeasure (V[k]×V[k]) ↦ (r:Measure (V[k]×V[k])))
        (crossoverFreeCholeskyShearFiber_disjoint_affine_transport k hT a b c d hab hcd hbc x v)
  change (crossoverFreeCholeskyRowKernel k hT (x,v)).map G=
    (crossoverFreeCholeskyRowKernel k h₁ p).prod (crossoverFreeCholeskyRowKernel k h₂ q)
  simp only [crossoverFreeCholeskyRowKernel_apply]
  change (μ.map F).map G=((crossoverFreeCholeskyShearFiber k h₁ p:Measure V[k]).map L).prod
    ((crossoverFreeCholeskyShearFiber k h₂ q:Measure V[k]).map R)
  rw [Measure.map_map hG (hE (x,v)),hEq,← Measure.map_map ((hE p).prodMap (hE q)) hH,hm,
    Measure.map_prod_map _ _ (hE p) (hE q)]

end NHBandPoisson
