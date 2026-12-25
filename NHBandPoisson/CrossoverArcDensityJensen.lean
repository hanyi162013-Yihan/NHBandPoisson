module

public import NHBandPoisson.CrossoverArcCompanionDensity
public import NHBandPoisson.CrossoverArcFiniteJensen
public import NHBandPoisson.CrossoverArcWindowPalmPair

/-! A bound on the integrated spatial determinant density around the
circle yields the pair estimate on the entire root window. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory Metric Set Real
open scoped ENNReal ComplexConjugate

namespace NHBandPoisson

variable {W l : ℕ}
local notation "M" => BandMatrix W l

def crossoverRingArcWindowRootMeasure (A : Finset (Fin l)) (a : Fin l→ℂ) (ε : ℂ)
    (D : Set ℂ) : Measure (M × ℂ) :=
  (crossoverArcSimpleRootGraphMeasure (matrixLaw W l) A a ε).restrict (Prod.snd ⁻¹' D)

theorem lintegral_crossoverRingArcWindowRootMeasure
    (A : Finset (Fin l)) (a : Fin l→ℂ) (ε : ℂ) {D : Set ℂ} (hD : MeasurableSet D)
    (F : M × ℂ→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x,F x ∂crossoverRingArcWindowRootMeasure A a ε D)=
      ∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
        (Prod.snd ⁻¹' D).indicator F (X,z)) ∂matrixLaw W l := by
  have hpre : MeasurableSet ((Prod.snd : M × ℂ→ℂ) ⁻¹' D) := measurable_snd hD
  rw [crossoverRingArcWindowRootMeasure,← lintegral_indicator hpre]
  exact lintegral_crossoverArcSimpleRootGraphMeasure (matrixLaw W l) A a ε _ (hF.indicator hpre)

theorem ae_crossoverRingArcWindowRootMeasure_simpleRoot
    (A : Finset (Fin l)) (a : Fin l→ℂ) (ε : ℂ) (D : Set ℂ) :
    ∀ᵐ x ∂crossoverRingArcWindowRootMeasure (W:=W) A a ε D,
      x.2∈crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A x.1 a ε) := by
  let F (x : M × ℂ) := (crossoverRingArcPencilPolynomial A x.1 a ε).eval x.2
  let G (x : M × ℂ) := (crossoverRingArcPencilPolynomial A x.1 a ε).derivative.eval x.2
  have hF : Measurable F := (continuous_eval_crossoverRingArcPencil A a ε).measurable
  have hG : Measurable G := (continuous_eval_derivative_crossoverRingArcPencil A a ε).measurable.comp
    measurable_swap
  let S : Set (M × ℂ) := {x | F x=0 ∧ G x≠0}
  have hS : MeasurableSet S := (measurableSet_eq_fun hF measurable_const).inter
    ((measurableSet_eq_fun hG measurable_const).compl)
  unfold crossoverRingArcWindowRootMeasure
  apply ae_restrict_of_ae
  change ∀ᵐ x ∂crossoverArcSimpleRootGraphMeasure (matrixLaw W l) A a ε,x∈S
  rw [ae_iff]
  change crossoverArcSimpleRootGraphMeasure (matrixLaw W l) A a ε Sᶜ=0
  rw [crossoverArcSimpleRootGraphMeasure,Measure.bind_apply hS.compl
    (measurable_crossoverArcSimpleRootGraphFiber A a ε).aemeasurable]
  suffices h : ∀ X : M,crossoverArcSimpleRootGraphFiber A a ε X Sᶜ=0 by simp [h]
  intro X
  unfold crossoverArcSimpleRootGraphFiber
  rw [Measure.sum_apply _ hS.compl]
  calc
    _ = ∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),(0:ℝ≥0∞) := by
      apply tsum_congr
      intro z
      rw [Measure.dirac_apply' _ hS.compl]
      have hz : (X,(z:ℂ))∈S := z.property
      simp [hz]
    _ = 0 := tsum_zero

theorem measurable_crossoverRingArcGaugedCompanion_sq
    (A : Finset (Fin l)) (a : Fin l→ℂ) (ε : ℂ) (b : ℂ→ℂ) (hb : Measurable b) :
    Measurable (fun x : (M × ℂ) × ℂ ↦ ‖Complex.exp (-x.2*conj (b x.1.2))*
      (crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial A x.1.1 a ε)
        x.1.2).eval x.2‖^2) := by
  let Q (x : (M × ℂ) × ℂ) := crossoverRingArcCompanionQuotient A x.1.1 a ε x.1.2 x.2
  let D (x : (M × ℂ) × ℂ) := (crossoverRingArcPencilPolynomial A x.1.1 a ε).derivative.eval x.1.2
  let F (x : M × ℂ) := (crossoverRingArcPencilPolynomial A x.1 a ε).eval x.2
  have hF : Measurable F := (continuous_eval_crossoverRingArcPencil A a ε).measurable
  have hD : Measurable D := (continuous_eval_derivative_crossoverRingArcPencil A a ε).measurable.comp
    (measurable_swap.comp measurable_fst)
  let T (x : (M × ℂ) × ℂ) := (x.1.1,x.1.2+x.2)
  have hT : Measurable T := measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  have hEq (x : (M × ℂ) × ℂ) :
      Q x=if x.2=0 then D x else (F (T x)-F x.1)/x.2 := by
    rcases x with ⟨⟨X,z⟩,w⟩
    by_cases hw : w=0
    · subst w
      simpa only [ite_true,Q,D] using crossoverRingArcCompanionQuotient_eval_zero A X a ε z
    · simp only [Q,ite_eq_right hw]
      let p := crossoverRingArcPencilPolynomial A X a ε
      have he := congrArg (Polynomial.eval w) (p.comp (Polynomial.X+Polynomial.C z)).divX_mul_X_add
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
        Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,zero_add] at he
      apply (eq_div_iff hw).mpr
      rw [add_comm w z] at he
      exact eq_sub_of_add_eq he
  have hQ : Measurable Q := by
    change Measurable (fun x : (M × ℂ) × ℂ ↦ Q x)
    simp only [hEq]
    exact hD.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (((hF.comp hT).sub (hF.comp measurable_fst)).div measurable_snd)
  have hExp : Measurable (fun x : (M × ℂ) × ℂ ↦ Complex.exp (-x.2*conj (b x.1.2))) :=
    Complex.continuous_exp.measurable.comp (measurable_snd.neg.mul
      (Complex.continuous_conj.measurable.comp (hb.comp measurable_fst.snd)))
  unfold crossoverArcPinnedCompanionPolynomial
  simp only [Polynomial.eval_mul,Polynomial.eval_C]
  exact (hExp.mul (hD.inv.mul hQ)).norm.pow_const (2:ℕ)

set_option maxHeartbeats 4200000 in
theorem lintegral_crossoverRingArcWindowFactorial_le_spatialDensity
    {k m n : ℕ} (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (A : Finset (Fin (l+1)))
    (hA : A.Nonempty) (a : Fin (l+1)→ℂ) {ε : ℂ} (hε : ε≠0)
    (b : ℂ→ℂ) (hb : Measurable b) {D : Set ℂ} (hD : IsCompact D)
    {δ P C : ℝ} (hδ : 0<δ) (hP : 0<P) (hC : 0<C)
    (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ)
    (hMass : crossoverRingArcWindowRootMeasure (W:=1+k) A a ε D univ=ENNReal.ofReal P)
    (hCircle : ∀ w∈sphere (0:ℂ) (2*δ),
      (∫⁻ z in D,crossoverRingArcSpatialCompanionDensity h hm A a ε z w b)≤ENNReal.ofReal C) :
    let N (X : BandMatrix (1+k) (l+1)) := crossoverArcWindowEquationCount A X a ε D
    (∫⁻ X,((N X*(N X-1):ℕ):ℝ≥0∞) ∂matrixLaw (1+k) (l+1))≤
      ENNReal.ofReal (P*(Real.log (C/P)/(2*Real.log 2))) := by
  intro N
  let Ω := BandMatrix (1+k) (l+1) × ℂ
  let ν := crossoverRingArcWindowRootMeasure (W:=1+k) A a ε D
  let p (x : Ω) := crossoverRingArcPencilPolynomial A x.1 a ε
  let count (x : Ω) := crossoverArcCompanionEquationCount A x.1 a ε x.2 δ
  let F (x : Ω × ℂ) := ‖Complex.exp (-x.2*conj (b x.1.2))*
    (crossoverArcPinnedCompanionPolynomial (p x.1) x.1.2).eval x.2‖^2
  have hM : Measurable count := measurable_crossoverArcCompanionEquationCount A a ε δ
  have hF : Measurable F := measurable_crossoverRingArcGaugedCompanion_sq A a ε b hb
  have hCont (x : Ω) : Continuous (fun w ↦ F (x,w)) := by
    have hE : Continuous (fun w : ℂ ↦ Complex.exp (-w*conj (b x.2))) :=
      Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    have hQ : Continuous (fun w : ℂ ↦ (crossoverArcPinnedCompanionPolynomial (p x) x.2).eval w) :=
      Polynomial.continuous _
    exact (hE.mul hQ).norm.pow 2
  have hPt : ∀ᵐ x ∂ν,Real.exp ((2*Real.log 2)*(count x:ℝ))≤circleAverage (fun w ↦ F (x,w)) 0 (2*δ) := by
    filter_upwards [ae_crossoverRingArcWindowRootMeasure_simpleRoot (W:=1+k) A a ε D] with x hx
    have hQ := eval_zero_crossoverArcPinnedCompanionPolynomial (p x) x.2 hx.2
    have hC' := crossover_exp_crossoverArcDiskRootCount_le
      (crossoverArcPinnedCompanionPolynomial (p x) x.2) (-conj (b x.2)) (hQ ▸ one_ne_zero) hδ
    have hI := crossoverArcCompanionEquationCount_le_diskRootCount A x.1 a ε x.2 δ hx.1 hx.2
    have hI' : (count x:ℝ)≤(crossoverArcDiskRootCount δ
        (crossoverArcPinnedCompanionPolynomial (p x) x.2):ℝ) := by
      dsimp only [count,p]
      exact_mod_cast hI
    have hlo : (2*Real.log 2:ℝ)≥0 := by positivity
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI' hlo)).trans ?_
    simpa [F,crossoverTiltedPolynomial,hQ,mul_comm,neg_mul,mul_neg] using hC'
  have hFi (w : ℂ) : Measurable (fun x : Ω ↦ ENNReal.ofReal (F (x,w))) :=
    (hF.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hCi (w : ℂ) (hw : w∈sphere (0:ℂ) (2*δ)) :
      (∫⁻ x,ENNReal.ofReal (F (x,w)) ∂ν)≤ENNReal.ofReal C := by
    let ψ : ℂ→ℝ≥0∞ := D.indicator (fun _ ↦ 1)
    have hψ : Measurable ψ := measurable_const.indicator hD.measurableSet
    have hTop (z : ℂ) : ψ z≠⊤ := by by_cases hz : z∈D <;> simp [ψ,hz]
    have hEq (x : Ω) : (Prod.snd ⁻¹' D).indicator (fun x ↦ ENNReal.ofReal (F (x,w))) x=
        crossoverRingArcGaugedCompanionMark A a ε w b ψ x := by
      by_cases hx : x.2∈D <;> simp [F,p,ψ,crossoverRingArcGaugedCompanionMark,hx]
    rw [lintegral_crossoverRingArcWindowRootMeasure A a ε hD.measurableSet _ (hFi w)]
    refine (lintegral_congr (fun X : BandMatrix (1+k) (l+1) ↦ tsum_congr
      (fun z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε) ↦
        hEq (X,(z:ℂ))))).le.trans ?_
    refine (lintegral_crossoverRingArcGaugedCompanion_le_density h hm A a hε w b hb ψ hψ hTop).trans ?_
    refine le_trans ?_ (hCircle w hw)
    rw [← lintegral_indicator hD.measurableSet]
    refine (lintegral_congr fun z ↦ ?_).le
    by_cases hz : z∈D <;> simp [ψ,hz]
  have hVal := lintegral_natCount_le_log_circleMoment_finiteMeasure ν hP hMass hC
    (by positivity : 0<2*Real.log 2) (by positivity : 0<2*δ) count hM F hF hCont
    (fun _ _ ↦ sq_nonneg _) hPt hCi
  have hCount := lintegral_crossoverRingArcWindowFactorial_le_shiftPalm (by omega : 0<1+k)
    A hA a hε hD hDiam
  refine hCount.trans ?_
  refine le_trans ?_ hVal
  let G (x : Ω) := (Prod.snd ⁻¹' D).indicator (fun x ↦ (count x:ℝ≥0∞)) x
  have hG₀ : Measurable (fun x ↦ (count x:ℝ≥0∞)) :=
    (Measurable.of_discrete (f:=fun z : ℕ ↦ (z:ℝ≥0∞))).comp hM
  have hG : Measurable G := hG₀.indicator (measurable_snd hD.measurableSet)
  rw [lintegral_crossoverRingArcWindowRootMeasure A a ε hD.measurableSet _ hG₀]
  change _≤∫⁻ X,∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
    G (X,z) ∂matrixLaw (1+k) (l+1)
  rw [lintegral_crossoverRingArcRootSum_eq_shiftPalmMeasure (by omega : 0<1+k) A hA a hε G hG,
    ← lintegral_indicator hD.measurableSet]
  refine (lintegral_congr fun z ↦ ?_).le
  by_cases hz : z∈D <;> simp [G,count,hz]

end NHBandPoisson
