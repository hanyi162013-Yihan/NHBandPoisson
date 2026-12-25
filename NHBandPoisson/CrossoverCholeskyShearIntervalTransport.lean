module

public import NHBandPoisson.CrossoverBrownianShearIntervalRescaling
public import NHBandPoisson.CrossoverFreeCholeskyState
public import NHBandPoisson.CrossoverShearRightTransport

/-! Left translation by the inverse of the starting Cholesky factor
transports a restricted shear law to the free row law of the
translated prefix on that time interval. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

def crossoverCholeskyStateRebase (k : ℕ) (a : unitInterval) (φ : C(unitInterval,unitInterval)) (x : X[k]) : X[k] :=
  let A (t : unitInterval) := crossoverPositiveShearPathWeight k (x,t)
  (crossoverRebasedIntervalPath a φ x.1,
    ⟨fun t ↦ (A a)⁻¹*A (φ t),continuous_const.matrix_mul
      ((continuous_crossoverPositiveShearPathWeight k).comp (continuous_const.prodMk φ.continuous))⟩)

theorem continuous_crossoverCholeskyStateRebase (k : ℕ) (a : unitInterval) (φ : C(unitInterval,unitInterval)) :
    Continuous (crossoverCholeskyStateRebase k a φ) := by
  let A (x : X[k]) := crossoverPositiveShearPathWeight k (x,a)
  have hA : Continuous A := (continuous_crossoverPositiveShearPathWeight k).comp
    (continuous_id.prodMk continuous_const)
  have hInv : Continuous (fun x ↦ (A x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_matrix_inv (A x) ?_).comp (f:=A) hA.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_det_crossoverPositiveShearPathWeight k (x,a)).ne_zero
  unfold crossoverCholeskyStateRebase
  apply Continuous.prodMk ((crossoverRebasedIntervalPath a φ).continuous.comp continuous_fst)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (hInv.comp continuous_fst).matrix_mul ((continuous_crossoverPositiveShearPathWeight k).comp
    (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))

theorem crossoverPositiveShearPathWeight_rebase (k : ℕ) (a : unitInterval)
    (φ : C(unitInterval,unitInterval)) (x : X[k]) (t : unitInterval) :
    crossoverPositiveShearPathWeight k (crossoverCholeskyStateRebase k a φ x,t)=
      (crossoverPositiveShearPathWeight k (x,a))⁻¹*crossoverPositiveShearPathWeight k (x,φ t) := by
  let A (u : unitInterval) := crossoverPositiveShearPathWeight k (x,u)
  have hLow (u : unitInterval) : (A u).IsLowerTriangular :=
    (crossoverPositiveShearPathWeight_lower_and_diag k (x,u)).1
  have hUnit : IsUnit (A a).det := isUnit_det_crossoverPositiveShearPathWeight k (x,a)
  let _ : Invertible (A a) := ((Matrix.isUnit_iff_isUnit_det _).mpr hUnit).invertible
  have hInv : (A a)⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular (hLow a)
  have hMul : ((A a)⁻¹*A (φ t)).IsLowerTriangular := hInv.mul (hLow (φ t))
  have hDiag (u : unitInterval) (i : Fin k) : A u i i=(Real.exp (x.1 u i):ℂ) := by
    simp only [A,crossoverPositiveShearPathWeight,lt_irrefl,ite_false,ite_true]
  have hInvDiag (i : Fin k) : (A a)⁻¹ i i=(Real.exp (-(x.1 a i)):ℂ) := by
    have h := ginibreLowerTriangular_mul_diag (A a) (A a)⁻¹ (hLow a) hInv i
    rw [Matrix.mul_nonsing_inv _ hUnit,Matrix.one_apply_eq,hDiag] at h
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (x.1 a i)))
    rw [← h,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  change crossoverPositiveShearPathWeight k (crossoverCholeskyStateRebase k a φ x,t)=(A a)⁻¹*A (φ t)
  ext i j
  unfold crossoverPositiveShearPathWeight
  split_ifs with hij heq
  · exact (hMul hij).symm
  · subst j
    rw [ginibreLowerTriangular_mul_diag _ _ hInv (hLow (φ t)),hInvDiag,hDiag,
      ← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    change x.1 (φ t) i-x.1 a i=-(x.1 a i)+x.1 (φ t) i
    ring
  · rfl

theorem crossoverTriangularShearWeight_rebase (k : ℕ) (a : unitInterval) (φ : C(unitInterval,unitInterval))
    (x : X[k]) (b : P) (t : unitInterval) :
    crossoverTriangularShearWeight k ((crossoverCholeskyStateRebase k a φ x,
      crossoverRebasedIntervalPath a φ b),t)=
      crossoverTriangularShearWeight k ((x,b),φ t) *
        ((Real.exp (-b a):ℂ) • crossoverPositiveShearPathWeight k (x,a)) := by
  let A (u : unitInterval) := crossoverPositiveShearPathWeight k (x,u)
  change (Real.exp (b (φ t)-b a):ℂ) • (crossoverPositiveShearPathWeight k
    (crossoverCholeskyStateRebase k a φ x,t))⁻¹=
      ((Real.exp (b (φ t)):ℂ) • (A (φ t))⁻¹)*((Real.exp (-b a):ℂ) • A a)
  rw [crossoverPositiveShearPathWeight_rebase,Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_crossoverPositiveShearPathWeight k (x,a)),
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,← Real.exp_add,sub_eq_add_neg]

theorem crossoverFreeCholeskyShearFiber_affine_transport (k : ℕ) {T : ℝ} (hT : 0<T)
    (a b : unitInterval) (hab : a<b) (x : X[k]) (v : P) :
    let φ := crossoverAffineTime a b hab.le
    let hShort : 0<T*((b:ℝ)-(a:ℝ)) := mul_pos hT (sub_pos.mpr hab)
    let C := (Real.exp (-v a):ℂ) • crossoverPositiveShearPathWeight k (x,a)
    ((crossoverFreeCholeskyShearFiber k hT (x,v)).map (crossoverRebasedIntervalPath a φ)).map
        (crossoverShearRightTransport C)=
      crossoverFreeCholeskyShearFiber k hShort
        (crossoverCholeskyStateRebase k a φ x,crossoverRebasedIntervalPath a φ v) := by
  intro φ hShort C
  let w (t : unitInterval) := crossoverTriangularShearWeight k ((x,v),t)
  let q (t : Unit×unitInterval) := w (φ t.2)
  have hw : Continuous w := (continuous_crossoverTriangularShearWeight k).comp
    (continuous_const.prodMk continuous_id)
  have hq : Continuous q := hw.comp (φ.continuous.comp continuous_snd)
  have hPos : 0<T/2*((b:ℝ)-(a:ℝ)) := mul_pos (half_pos hT) (sub_pos.mpr hab)
  obtain ⟨Q,_,hQ⟩ := exists_crossoverBrownianShear_fiber_limit k hPos q hq
  have hQ' : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m (T/2*((b:ℝ)-(a:ℝ))) (w ∘ φ))
      atTop (𝓝 (Q ())) := hQ ()
  have hP := tendsto_crossoverFreeCholeskyShearFiber k hT (x,v)
  have hRestr := crossoverBrownianShearFiber_affine_restriction k (half_pos hT).le
    w hw a b hab.le hP hQ'
  rw [hRestr]
  have hR := tendsto_crossoverFreeCholeskyShearFiber k hShort
    (crossoverCholeskyStateRebase k a φ x,crossoverRebasedIntervalPath a φ v)
  have hWeight : (fun t ↦ crossoverTriangularShearWeight k ((crossoverCholeskyStateRebase k a φ x,
      crossoverRebasedIntervalPath a φ v),t))=(fun t ↦ (w ∘ φ) t*C) :=
    funext fun t ↦ crossoverTriangularShearWeight_rebase k a φ x v t
  rw [hWeight,show T*((b:ℝ)-(a:ℝ))/2=T/2*((b:ℝ)-(a:ℝ)) by ring] at hR
  exact (crossoverBrownianShearFiber_rightTransport (w ∘ φ) C hQ' hR).symm

theorem crossoverFreeCholeskyShearFiber_disjoint_affine_transport (k : ℕ) {T : ℝ} (hT : 0<T)
    (a b c d : unitInterval) (hab : a<b) (hcd : c<d) (hbc : b≤c) (x : X[k]) (v : P) :
    let φ := crossoverAffineTime a b hab.le
    let ψ := crossoverAffineTime c d hcd.le
    let h₁ : 0<T*((b:ℝ)-(a:ℝ)) := mul_pos hT (sub_pos.mpr hab)
    let h₂ : 0<T*((d:ℝ)-(c:ℝ)) := mul_pos hT (sub_pos.mpr hcd)
    let C₁ := (Real.exp (-v a):ℂ) • crossoverPositiveShearPathWeight k (x,a)
    let C₂ := (Real.exp (-v c):ℂ) • crossoverPositiveShearPathWeight k (x,c)
    (crossoverFreeCholeskyShearFiber k hT (x,v)).map (fun f : V[k] ↦
      (crossoverShearRightTransport C₁ (crossoverRebasedIntervalPath a φ f),
        crossoverShearRightTransport C₂ (crossoverRebasedIntervalPath c ψ f)))=
      (crossoverFreeCholeskyShearFiber k h₁
        (crossoverCholeskyStateRebase k a φ x,crossoverRebasedIntervalPath a φ v)).prod
      (crossoverFreeCholeskyShearFiber k h₂
        (crossoverCholeskyStateRebase k c ψ x,crossoverRebasedIntervalPath c ψ v)) := by
  intro φ ψ h₁ h₂ C₁ C₂
  let μ := crossoverFreeCholeskyShearFiber k hT (x,v)
  let A : V[k] →L[ℝ] V[k] := crossoverRebasedIntervalPath a φ
  let B : V[k] →L[ℝ] V[k] := crossoverRebasedIntervalPath c ψ
  let L := crossoverShearRightTransport C₁
  let R := crossoverShearRightTransport C₂
  have hL : Measurable L := (continuous_crossoverShearRightTransport C₁).measurable
  have hR : Measurable R := (continuous_crossoverShearRightTransport C₂).measurable
  have hφ (t : unitInterval) : a≤φ t ∧ φ t≤c := by
    have h₀ := monotone_crossoverAffineTime a b hab.le (show (0:unitInterval)≤t from t.2.1)
    have h₁' := monotone_crossoverAffineTime a b hab.le (show t≤(1:unitInterval) from t.2.2)
    exact ⟨by simpa only [φ,crossoverAffineTime_zero] using h₀,
      (show φ t≤b by simpa only [φ,crossoverAffineTime_one] using h₁').trans hbc⟩
  have hψ (t : unitInterval) : c≤ψ t := by
    have h := monotone_crossoverAffineTime c d hcd.le (show (0:unitInterval)≤t from t.2.1)
    simpa only [ψ,crossoverAffineTime_zero] using h
  have hInd : IndepFun A B (μ:Measure V[k]) :=
    indepFun_crossoverBrownianShearFiber_disjoint_paths k (half_pos hT).le _
      (tendsto_crossoverFreeCholeskyShearFiber k hT (x,v)) a c φ ψ hφ hψ
  have hPair : μ.map (fun f ↦ (L (A f),R (B f)))=(μ.map (L ∘ A)).prod (μ.map (R ∘ B)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    exact (hInd.comp hL hR).map_prod_eq_prod_map_map
      (hL.comp A.continuous.measurable).aemeasurable (hR.comp B.continuous.measurable).aemeasurable
  have hMap (D E : V[k]→V[k]) (hD : Measurable D) (hE : Measurable E) :
      (μ.map D).map E=μ.map (E ∘ D) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hE hD
  change μ.map (fun f ↦ (L (A f),R (B f)))=_
  rw [hPair,← hMap A L A.continuous.measurable hL,← hMap B R B.continuous.measurable hR]
  exact congrArg₂ ProbabilityMeasure.prod (crossoverFreeCholeskyShearFiber_affine_transport k hT a b hab x v)
    (crossoverFreeCholeskyShearFiber_affine_transport k hT c d hcd x v)

end NHBandPoisson
