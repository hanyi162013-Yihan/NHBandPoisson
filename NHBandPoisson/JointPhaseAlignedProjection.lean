module

public import NHBandPoisson.JointPhaseAmplitudeGaussian

/-! Orthogonal projection onto the aligned kernel splits into the
amplitude projection and independent within-row and within-column regressions. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

abbrev PathPhaseSupportedEntry (W n : ℕ) := OpenDirectedEntry (W+2) (n+1)

def pathPhaseSupportedValues (H : PathPhaseMatrix W n) : PathPhaseSupportedEntry W n → ℂ :=
  fun p ↦ H p.val.1 p.val.2

theorem pathPhase_assembleOpen_supportedValues (H : PathPhaseMatrix W n)
    (hS : ∀ p q,¬OpenAdjacent p.1 q.1 → H p q=0) :
    assembleOpen (pathPhaseSupportedValues H)=H := by
  ext p q
  by_cases h : OpenAdjacent p.1 q.1 <;> simp [assembleOpen,pathPhaseSupportedValues,h,hS p q]

theorem pathPhase_supportedValues_assembleOpen (x : PathPhaseSupportedEntry W n → ℂ) :
    pathPhaseSupportedValues (assembleOpen x)=x := by
  funext p
  simp [pathPhaseSupportedValues,assembleOpen,p.property]

theorem pathPhase_sum_supported_product (A H : PathPhaseMatrix W n)
    (hA : ∀ p q,¬OpenAdjacent p.1 q.1 → A p q=0) :
    (∑ p : PathPhaseSupportedEntry W n,conj (A p.val.1 p.val.2)*H p.val.1 p.val.2)=
      ∑ p,∑ q,conj (A p q)*H p q := by
  rw [← Fintype.sum_prod_type (fun p : PathPhaseSite W n × PathPhaseSite W n ↦
    conj (A p.1 p.2)*H p.1 p.2)]
  have hSum := Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
    (p:=fun p : PathPhaseSite W n × PathPhaseSite W n ↦ OpenAdjacent p.1.1 p.2.1)
    (fun p ↦ conj (A p.1 p.2)*H p.1 p.2)
  simp only [Finset.subtype_univ] at hSum
  rw [hSum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : OpenAdjacent p.1.1 p.2.1 <;> simp [h,hA p.1 p.2]

theorem pathPhase_sum_amplitude_product (A : PathPhaseMatrix W n) (D : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hA : ∀ p q,¬OpenAdjacent p.1 q.1 → A p q=0) :
    (∑ p,∑ q,conj (A p q)*pathPhaseLiftMatrix W D p q)=
      ∑ k : PathPhaseAmplitudeEntry n,conj (A (k.val.1,0) (k.val.2,0))*D k.val.1 k.val.2 := by
  have hsum (p : PathPhaseSite W n) :
      (∑ q,conj (A p q)*pathPhaseLiftMatrix W D p q)=
        if p.2=0 then ∑ j,conj (A p (j,0))*D p.1 j else 0 := by
    by_cases hp : p.2=0
    · rw [ite_eq_left hp,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_succ]
      simp [pathPhaseLiftMatrix,hp]
    · simp [pathPhaseLiftMatrix,hp]
  simp_rw [hsum]
  have h (i : Fin (n+1)) :
      (∑ a : Fin (W+2),if a=0 then ∑ j,conj (A (i,a) (j,0))*D i j else 0)=
        ∑ j,conj (A (i,0) (j,0))*D i j := by
    rw [Fin.sum_univ_succ]
    simp
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [← Fintype.sum_prod_type (fun p : Fin (n+1) × Fin (n+1) ↦ conj (A (p.1,0) (p.2,0))*D p.1 p.2)]
  have hSum := Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
    (p:=fun p : Fin (n+1) × Fin (n+1) ↦ OpenAdjacent p.1 p.2)
    (fun p ↦ conj (A (p.1,0) (p.2,0))*D p.1 p.2)
  simp only [Finset.subtype_univ] at hSum
  rw [hSum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h' : OpenAdjacent p.1 p.2 <;> simp [h',hA (p.1,0) (p.2,0)]

theorem pathPhaseLiftMatrix_sub (A D : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pathPhaseLiftMatrix W (A-D)=pathPhaseLiftMatrix W A-pathPhaseLiftMatrix W D := by
  ext p q
  by_cases h : p.2=0 ∧ q.2=0 <;> simp [pathPhaseLiftMatrix,h]

theorem pathPhaseAmplitudePart_supported {H : PathPhaseMatrix W n}
    (hS : ∀ p q,¬OpenAdjacent p.1 q.1 → H p q=0) (i j : Fin (n+1)) (h : ¬OpenAdjacent i j) :
    pathPhaseAmplitudePart H i j=0 := hS (i,0) (j,0) h

theorem pathPhase_assembleOpen_support (x : PathPhaseSupportedEntry W n → ℂ) (p q : PathPhaseSite W n)
    (h : ¬OpenAdjacent p.1 q.1) : assembleOpen x p q=0 := by simp [assembleOpen,h]

set_option maxHeartbeats 2200000 in
theorem pathPhaseAlignedProjection_eq {J : Type*} [Fintype J] [DecidableEq J]
    (u t : Fin (n+1) → ℝ) (hu : ∀ i,0<u i) (ht : ∀ i,0<t i)
    (B : Matrix (PathPhaseSupportedEntry W n) J ℂ) (hB : (Bᴴ*B).det≠0)
    (hRange : ∀ v : PathPhaseSupportedEntry W n → ℂ,
      (∃ y, B*ᵥy=v) ↔
        pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*assembleOpen v=0 ∧
        assembleOpen v*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0)
    (x : PathPhaseSupportedEntry W n → ℂ) :
    let H := assembleOpen x
    let T := pathPhaseAmplitudeBasis u t
    let a := pathPhaseAmplitudeValues (pathPhaseAmplitudePart H)
    assembleOpen (kernelCoordinateProjection B*ᵥx)=
      pathPhaseLiftMatrix W (pathPhaseAssembleAmplitude (kernelCoordinateProjection T*ᵥa))+
        pathPhaseProjectNoise u t H := by
  intro H T a
  let v := kernelCoordinateProjection T*ᵥa
  let D := pathPhaseAssembleAmplitude v
  let F := pathPhaseLiftMatrix W D+pathPhaseProjectNoise u t H
  let q := pathPhaseSupportedValues F
  obtain ⟨y,hy⟩ := kernelCoordinateProjection_mem T a
  have hD : D=pathAmplitudeExpansion u t y := by
    exact (congrArg pathPhaseAssembleAmplitude hy.symm).trans (pathPhaseAssembleAmplitude_mulVec_basis u t y)
  have hS (p q' : PathPhaseSite W n) (h : ¬OpenAdjacent p.1 q'.1) : F p q'=0 := by
    simp [F,pathPhaseLiftMatrix,hD,pathAmplitudeExpansion_supported u t y _ _ h,
      pathPhaseProjectNoise_supported _ _ _ _ _ h]
  have hq : assembleOpen q=F := pathPhase_assembleOpen_supportedValues F hS
  have hF : kernelCoordinateProjection B*ᵥx=q := by
    apply kernelCoordinateProjection_mulVec_eq_of_constraints B hB
    · apply (hRange q).mpr
      rw [hq]
      change _ ᵥ* (pathPhaseLiftMatrix W D+pathPhaseProjectNoise u t H)=0 ∧
        (pathPhaseLiftMatrix W D+pathPhaseProjectNoise u t H)*ᵥ _=0
      rw [hD]
      exact ⟨pathPhaseAlignedKernel_expansion_left u t hu y H,pathPhaseAlignedKernel_expansion_right u t ht y H⟩
    · funext e
      let A := assembleOpen (B.col e)
      have hA₀ : ∃ z, B*ᵥz=B.col e := ⟨Pi.single e 1,Matrix.mulVec_single_one _ _⟩
      have hA := (hRange _).mp hA₀
      have hAs : ∀ p q',¬OpenAdjacent p.1 q'.1 → A p q'=0 := pathPhase_assembleOpen_support _
      let G := pathPhaseAmplitudePart H-D
      let N := pathPhaseMixedColumnNormal u H+pathPhaseMixedRowNormal t H
      have hResidual : H-F=pathPhaseLiftMatrix W G+N := by
        unfold F G N
        rw [pathPhaseLiftMatrix_sub]
        nth_rw 1 [pathPhase_eq_amplitude_add_noise_add_mixedNormal u t H (pathPhase_assembleOpen_support x)]
        abel
      have hAmp :
          (∑ p : PathPhaseAmplitudeEntry n,conj (A (p.val.1,0) (p.val.2,0))*G p.val.1 p.val.2)=0 := by
        obtain ⟨b,hb⟩ := pathPhaseAlignedKernel_eq_expansion u t hu ht A hAs hA.1 hA.2
        have hAmpA : pathPhaseAmplitudePart A=pathAmplitudeExpansion u t b := by
          ext i j
          change A (i,0) (j,0)=_
          rw [hb,Matrix.add_apply,pathPhaseProjectNoise_amplitude_zero,add_zero]
          simp [pathPhaseLiftMatrix]
        have hAmpG : pathPhaseAmplitudeValues G = a-v := by
          funext p
          simp [G,a,D,pathPhaseAssembleAmplitude,p.property,pathPhaseAmplitudeValues]
        have hStar : Tᴴ*ᵥ(a-v)=0 :=
          star_mulVec_projection_residual T (pathPhaseAmplitudeBasis_gram_det_ne_zero u t hu ht) a
        have hDot : (∑ p : PathPhaseAmplitudeEntry n,conj ((T*ᵥb) p)*(a-v) p)=0 := by
          change (fun p ↦ conj ((T*ᵥb) p)) ⬝ᵥ (a-v)=0
          have hC : (fun p ↦ conj ((T*ᵥb) p))=(fun i ↦ conj (b i)) ᵥ*Tᴴ := by
            funext p
            simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,map_sum,map_mul,Matrix.conjTranspose_apply]
            exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
          rw [hC,← Matrix.dotProduct_mulVec,hStar,dotProduct_zero]
        change (∑ p : PathPhaseAmplitudeEntry n,conj (pathPhaseAmplitudeValues (pathPhaseAmplitudePart A) p)*
          pathPhaseAmplitudeValues G p)=0
        rw [hAmpA,← pathPhaseAmplitudeBasis_mulVec,hAmpG]
        exact hDot
      have hEq (p : PathPhaseSupportedEntry W n) :
          Bᴴ e p*(x-q) p=conj (A p.val.1 p.val.2)*(H-F) p.val.1 p.val.2 := by
        simp [A,H,Matrix.conjTranspose_apply,Complex.star_def,Matrix.col,assembleOpen,p.property,
          q,pathPhaseSupportedValues]
      rw [Matrix.mulVec_apply,dotProduct,Pi.zero_apply]
      change (∑ p,Bᴴ e p*(x-q) p)=0
      simp_rw [hEq]
      rw [pathPhase_sum_supported_product A (H-F) hAs,hResidual]
      calc
        _=(∑ p,∑ q',conj (A p q')*pathPhaseLiftMatrix W G p q')+
          (∑ p,∑ q',conj (A p q')*N p q') := by
            simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
        _=0 := by
          rw [pathPhase_sum_amplitude_product A G hAs,hAmp]
          exact zero_add _ |>.trans (pathPhaseMixedNormals_orthogonal u t A H hAs hA.1 hA.2)
  rw [hF,hq]

end NHBandPoisson
