module

public import NHBandPoisson.GinibreDisjointIntervalExponential
public import NHBandPoisson.GinibreFrameDiagonalRowIntegral
public import NHBandPoisson.QuadraticRingWeightedPrefix
public import NHBandPoisson.EuclideanGaussianReindex

/-! The scalar additive bridge obeys the same disjoint-interval
exponential estimate, with constant weights. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace NNReal

namespace NHBandPoisson

variable {n : ℕ}

def ginibreScalarDiagonalSiteReadout (a : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n+1) × Fin 1) :=
  WithLp.toLp 2 (fun p ↦ Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ i, a i) p.1)

theorem measurable_ginibreScalarDiagonalSiteReadout :
    Measurable (ginibreScalarDiagonalSiteReadout (n:=n)) := by
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply measurable_pi_iff.mpr
  intro p
  refine Fin.lastCases ?_ (fun i ↦ ?_) p.1
  · simp only [Fin.snoc_last]
    exact (Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i)).neg
  · simp only [Fin.snoc_castSucc]
    exact measurable_pi_apply _

private theorem ginibreScalarDiagonalSiteReadout_free (x : RingIncrements (n+1)) :
    ginibreScalarDiagonalSiteReadout (ringFreeIncrements x) =
      euclideanCoordinateReadout (Prod.fst : Fin (n+1) × Fin 1 → Fin (n+1))
        (WithLp.toLp 2 x.val) := by
  ext ⟨i,j⟩
  rw [euclideanCoordinateReadout_apply]
  change Fin.snoc (α:=fun _ ↦ ℝ) (ringFreeIncrements x) (-∑ l, ringFreeIncrements x l) i=x.val i
  refine Fin.lastCases ?_ (fun l ↦ ?_) i
  · have h := x.property
    change (∑ l, x.val l)=0 at h
    rw [Fin.sum_univ_castSucc] at h
    rw [Fin.snoc_last]
    change -(∑ l : Fin n, x.val l.castSucc)=x.val (Fin.last n)
    linarith only [h]
  · rw [Fin.snoc_castSucc]
    rfl

theorem exists_map_ginibreScalarDiagonalSiteReadout_covariance
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      let v := (C/W).toNNReal
      ∃ S : Matrix (Fin (n+1) × Fin 1) (Fin (n+1) × Fin 1) ℝ, S.PosSemidef ∧
        ((v:ℝ) • 1-S).PosSemidef ∧
        (ginibreScalarTangentFreeLaw n q W).map ginibreScalarDiagonalSiteReadout =
          multivariateGaussian 0 S := by
  obtain ⟨C,hC,h⟩ := exists_quadraticRingGaussianIncrementLaw_covariance_bound hδ hδ'
  refine ⟨C,hC,?_⟩
  intro n q W hq hBulk hW v
  obtain ⟨S,hS,hCov,hMap⟩ := h n hq hBulk hW
  let e : Fin (n+1) × Fin 1 → Fin (n+1) := Prod.fst
  have he : Function.Injective e :=
    fun a b h ↦ Prod.ext h (Subsingleton.elim a.2 b.2)
  have hEq : (((v:ℝ) • 1-S).submatrix e e)=((v:ℝ) • 1-S.submatrix e e) := by
    ext i j
    change (v:ℝ)*(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (e i) (e j)-S (e i) (e j)=
      (v:ℝ)*(1:Matrix (Fin (n+1) × Fin 1) (Fin (n+1) × Fin 1) ℝ) i j-S (e i) (e j)
    exact congrArg (fun x : ℝ ↦ (v:ℝ)*x-S (e i) (e j))
      (congrFun (congrFun (Matrix.submatrix_one (α:=ℝ) e he) i) j)
  refine ⟨S.submatrix e e,hS.submatrix e,hEq ▸ hCov.submatrix e,?_⟩
  let μ : Measure (RingIncrements (n+1)) := quadraticRingGaussianIncrementLaw q W n
  let f (x : RingIncrements (n+1)) := WithLp.toLp 2 x.val
  have hf : Measurable f := (MeasurableEquiv.toLp 2 _).measurable.comp measurable_subtype_coe
  change (μ.map ringFreeIncrements).map ginibreScalarDiagonalSiteReadout=_
  rw [Measure.map_map measurable_ginibreScalarDiagonalSiteReadout continuous_ringFreeIncrements.measurable]
  have heq : ginibreScalarDiagonalSiteReadout ∘ ringFreeIncrements=euclideanCoordinateReadout e ∘ f :=
    funext ginibreScalarDiagonalSiteReadout_free
  rw [heq,← Measure.map_map (euclideanCoordinateReadout e).continuous.measurable hf,
    show μ.map f=_ from hMap]
  exact (measurePreserving_euclideanCoordinateReadout_multivariateGaussian e 0 hS).map_eq

def ginibreScalarDiagonalIntervalSupport (j : ℕ) (a : Fin n → ℝ) : ℝ :=
  ginibreLinearSupport (ginibreDisjointIntervalVectors
    (fun _ : Fin (n+1) ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
    (ginibreCutIntervals (n+1)) j) (ginibreScalarDiagonalSiteReadout a)

theorem measurable_ginibreScalarDiagonalIntervalSupport (j : ℕ) :
    Measurable (ginibreScalarDiagonalIntervalSupport (n:=n) j) :=
  (lipschitzWith_ginibreDisjointIntervalSupport
    (fun _ : Fin (n+1) ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
    (ginibreCutIntervals (n+1)) j).continuous.measurable.comp
      measurable_ginibreScalarDiagonalSiteReadout

theorem ginibreScalarDiagonalIntervalSupport_le_sum_abs (j : ℕ) (a : Fin n→ℝ) :
    ginibreScalarDiagonalIntervalSupport j a≤
      ∑ i : Fin (n+1), |Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ k,a k) i| := by
  let B (_ : Fin (n+1)) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let J := ginibreCutIntervals (n+1)
  let x := ginibreScalarDiagonalSiteReadout a
  let b := Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ k,a k)
  change ginibreLinearSupport (ginibreDisjointIntervalVectors B J j) x≤∑ i,|b i|
  apply csSup_le ((ginibreDisjointIntervalVectors_nonempty B J j).image _)
  rintro _ ⟨_,⟨s,v,_,_,hSep,rfl⟩,rfl⟩
  let z := ∑ c∈s,ginibreIntervalNormalizedSketch B c (v c)
  have hBound (i : Fin (n+1)) : |z (i,0)|≤1 := by
    have h := sum_sq_ginibreDisjointIntervalSketch_site_le B s id v hSep i
    have hh : (z (i,0))^2≤1 := by simpa only [z,id_eq,Fin.sum_univ_one] using h
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs,one_pow] using hh
  change ⟪x,z⟫_ℝ≤_
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one,RCLike.inner_apply,starRingEnd_apply,star_trivial]
  apply Finset.sum_le_sum
  intro i _
  change z (i,0)*b i≤|b i|
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hBound i))

theorem exists_integral_exp_ginibreScalarDiagonalIntervalSupport_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ (n : ℕ) {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ∀ (j : ℕ) {t : ℝ}, 0≤t →
        let μ := ginibreScalarTangentFreeLaw n q W
        let F := ginibreScalarDiagonalIntervalSupport (n:=n) j
        Integrable (fun x ↦ Real.exp (t*F x)) μ ∧
          (∫ x, Real.exp (t*F x) ∂μ)≤
            Real.exp (C*t*j*Real.sqrt ((n+1:ℝ)/W)+D*t^2*((n+1:ℝ)/W)) := by
  obtain ⟨C,hC,hExp⟩ := exists_integral_exp_ginibreDisjointCutIntervalSupport_le
    (U:=Fin 1) (V:=EuclideanSpace ℝ (Fin 1))
  obtain ⟨D,hD,hCov⟩ := exists_map_ginibreScalarDiagonalSiteReadout_covariance hδ hδ'
  refine ⟨C*Real.sqrt D,by positivity,Real.pi^2/8*D,by positivity [Real.pi_pos],?_⟩
  intro n q W hq hBulk hW j t ht μ F
  let E := EuclideanSpace ℝ (Fin (n+1) × Fin 1)
  let B (i : Fin (n+1)) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let g (z : E) := Real.exp (t*ginibreLinearSupport
    (ginibreDisjointIntervalVectors B (ginibreCutIntervals (n+1)) j) z)
  let R := ginibreScalarDiagonalSiteReadout (n:=n)
  let v := (D/W).toNNReal
  have hR : Measurable R := measurable_ginibreScalarDiagonalSiteReadout
  obtain ⟨S,hS,hSD,hMap⟩ := hCov n hq hBulk hW
  have hv : 0<v := Real.toNNReal_pos.mpr (div_pos hD hW)
  have h := (hExp (Nat.succ_pos n) hv hS hSD B j).2 ht
  have hG : Integrable g (μ.map R) := by rw [hMap]; exact h.1
  refine ⟨hG.comp_measurable hR,?_⟩
  change (∫ x, g (R x) ∂μ)≤_
  rw [← integral_map hR.aemeasurable hG.aestronglyMeasurable,hMap]
  have hh : (∫ x, g x ∂multivariateGaussian 0 S) ≤
      Real.exp (C*t*j*Real.sqrt (((n+1:ℕ):ℝ)*(D/W))+
        (Real.pi^2/8)*t^2*(((n+1:ℕ):ℝ)*(D/W))) := by
    have hV : (v:ℝ)=D/W := Real.coe_toNNReal _ (by positivity)
    have hM := h.2
    rw [hV] at hM
    exact hM
  refine hh.trans_eq ?_
  rw [Nat.cast_succ,show (n+1:ℝ)*(D/W)=D*((n+1:ℝ)/W) by ring,Real.sqrt_mul hD.le]
  congr 1
  ring

end NHBandPoisson
