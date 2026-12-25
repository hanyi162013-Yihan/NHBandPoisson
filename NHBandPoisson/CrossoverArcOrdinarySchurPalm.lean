module

public import NHBandPoisson.CrossoverArcOrdinaryPalmMoments
public import NHBandPoisson.CrossoverRankOneMatrixPalmCoarea

/-! Rescaling ordinary pencil roots recovers the eigenvalue-indexed
rank-one Schur Palm coarea with the same matrix mark. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

theorem eval_crossoverArcOrdinaryPencil_eq_charpoly (A : M) (ε u : ℂ) :
    (crossoverArcOrdinaryPencil ε A).eval u=(-1:ℂ)^(Fintype.card I)*A.charpoly.eval (ε*u) := by
  unfold crossoverArcOrdinaryPencil
  rw [eval_crossoverArcRestrictionPencilPolynomial _ _ (Finset.Subset.refl _),Matrix.eval_charpoly]
  have hM : crossoverArcRestrictionMatrix Finset.univ Finset.univ A
      (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u=-(Matrix.scalar I (ε*u)-A) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [crossoverArcRestrictionMatrix,crossoverArcRestrictionWeight,Matrix.scalar_apply]
      ring
    · simp [crossoverArcRestrictionMatrix,Matrix.scalar_apply,Matrix.diagonal_apply_ne _ hij]
  rw [hM,Matrix.det_neg]

theorem derivative_eval_crossoverArcOrdinaryPencil_eq_charpoly (A : M) (ε u : ℂ) :
    (crossoverArcOrdinaryPencil ε A).derivative.eval u=
      (-1:ℂ)^(Fintype.card I)*(A.charpoly.derivative.eval (ε*u)*ε) := by
  have h₁ : HasDerivAt (fun t : ℂ ↦ ε*t) ε u := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul ε
  have h₂ := (A.charpoly.hasDerivAt (ε*u)).comp u h₁
  have h₃ : HasDerivAt (fun t : ℂ ↦ (-1:ℂ)^(Fintype.card I)*A.charpoly.eval (ε*t))
      ((-1:ℂ)^(Fintype.card I)*(A.charpoly.derivative.eval (ε*u)*ε)) u := by
    simpa only [Function.comp_def] using h₂.const_mul ((-1:ℂ)^(Fintype.card I))
  exact ((crossoverArcOrdinaryPencil ε A).hasDerivAt u).unique
    (h₃.congr_of_eventuallyEq (Filter.Eventually.of_forall (eval_crossoverArcOrdinaryPencil_eq_charpoly A ε)))

theorem crossoverArcOrdinaryRootSum_eq_orderedEigenvalues (A : M) (hA : A.charpoly.Separable)
    {ε : ℂ} (hε : ε≠0) (F : ℂ→ℝ≥0∞) :
    (∑' u : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε A),F u)=
      ∑ j : BandEigenvalueIndex W l,F (orderedEigenvalues A j/ε) := by
  let R := crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε A)
  have hSign : (-1:ℂ)^(Fintype.card I)≠0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hRoot (u : ℂ) : u∈R ↔ (ε*u)∈A.charpoly.roots := by
    change ((crossoverArcOrdinaryPencil ε A).eval u=0 ∧
      (crossoverArcOrdinaryPencil ε A).derivative.eval u≠0) ↔ _
    rw [eval_crossoverArcOrdinaryPencil_eq_charpoly,derivative_eval_crossoverArcOrdinaryPencil_eq_charpoly,
      Polynomial.mem_roots hA.ne_zero]
    constructor
    · exact fun h ↦ (mul_eq_zero.mp h.1).resolve_left hSign
    · intro h
      exact ⟨by rw [show A.charpoly.eval (ε*u)=0 from h,mul_zero],
        mul_ne_zero hSign (mul_ne_zero (eval_derivative_ne_zero_of_root_separable hA h) hε)⟩
  have hFix (v : ℂ) : ε*(v/ε)=v := by field_simp
  let E (j : BandEigenvalueIndex W l) : R :=
    ⟨orderedEigenvalues A j/ε,(hRoot _).2 (by
      rw [hFix]
      exact (mem_roots_iff_exists_orderedEigenvalues A _).2 ⟨j,rfl⟩)⟩
  have hInj : Function.Injective E := by
    intro i j h
    apply orderedEigenvalues_injective_of_separable hA
    have he := congrArg (fun u : R ↦ ε*(u:ℂ)) h
    change ε*(orderedEigenvalues A i/ε)=ε*(orderedEigenvalues A j/ε) at he
    simpa only [hFix] using he
  have hSurj : Function.Surjective E := by
    intro u
    obtain ⟨i,hi⟩ := (mem_roots_iff_exists_orderedEigenvalues A _).1 ((hRoot _).1 u.property)
    refine ⟨i,Subtype.ext ?_⟩
    change orderedEigenvalues A i/ε=u.val
    rw [hi,mul_comm,mul_div_cancel_right₀ _ hε]
  let e := Equiv.ofBijective E ⟨hInj,hSurj⟩
  calc
    _ = ∑' j : BandEigenvalueIndex W l,F (e j) := (e.tsum_eq (fun u ↦ F u)).symm
    _ = _ := tsum_fintype _

theorem lintegral_crossoverArcOrdinaryRootSum_eq_rankOneSchurPalm
    {k m n : ℕ} (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    {ε : ℂ} (hε : ε≠0) (F : BandMatrix (1+k) (l+1) × ℂ→ℝ≥0∞) (hF : Measurable F) :
    let d := schurFlagRingLayout h hm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    (∫⁻ A,(∑' u : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε A),F (A,u))
      ∂matrixLaw (1+k) (l+1)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ a : ℂ,∫⁻ u : ComplexUnitary (Fin 1⊕Fin m),crossoverRankOnePinConstraint d q a u *
          ∫⁻ y,ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,y)‖^2) *
            F ((crossoverRankOneRegressedMatrix d q a u y).submatrix d.symm d.symm,a/ε)
            ∂schurFlagRegressionSampleLaw S q γ
          ∂complexUnitaryHaar (Fin 1⊕Fin m) := by
  intro d S q γ
  let G (x : ℂ × BandMatrix (1+k) (l+1)) := F (x.2,x.1/ε)
  have hG : Measurable G := hF.comp (measurable_snd.prodMk (measurable_fst.div_const _))
  have he : ∀ᵐ A ∂matrixLaw (1+k) (l+1),
      (∑' u : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε A),F (A,u))=
        ∑ j : BandEigenvalueIndex (1+k) (l+1),G (orderedEigenvalues A j,A) :=
    (ae_charpoly_separable (W:=1+k) (ℓ:=l+1) (by omega)).mono
      (fun A hA ↦ crossoverArcOrdinaryRootSum_eq_orderedEigenvalues A hA hε (fun u ↦ F (A,u)))
  exact (lintegral_congr_ae he).trans (lintegral_crossoverRankOneMatrixPalmCoarea h hm G hG)

end NHBandPoisson
