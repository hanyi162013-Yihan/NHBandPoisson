module

public import NHBandPoisson.OpenJointPhaseFrames
public import NHBandPoisson.JointPhaseAlignedFibre
public import NHBandPoisson.JointProjectedDetFibre

/-! At fixed lines, the ordinary supported Gaussian determinant
moment is the aligned Gibbs fibre at their relative angles. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Frobenius ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseEntryVariance (W : ℕ) : ℝ≥0 :=
  (6*(W+2:ℝ≥0))⁻¹

theorem pathPhaseEntryVariance_pos (W : ℕ) : 0<pathPhaseEntryVariance W := by
  unfold pathPhaseEntryVariance
  positivity

theorem two_mul_pathPhaseEntryVariance (W : ℕ) : 2*(pathPhaseEntryVariance W:ℝ)=(3*(W+2:ℝ))⁻¹ := by
  unfold pathPhaseEntryVariance
  push_cast
  field_simp
  ring

theorem jointMatrixOfEntries_spectralDiagonal (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (z : ℂ) :
    jointMatrixOfEntries S (jointSpectralDiagonalEntries S z)=z • 1 := by
  have h := jointMatrixOfEntries_add_spectralDiagonal S hS 0 z
  have h0 : jointMatrixOfEntries S (0:JointSupportedEntry S → ℂ)=0 := by
    ext i j
    by_cases h : S i j <;> simp [jointMatrixOfEntries,h]
  rwa [zero_add,h0,zero_add] at h

theorem jointAugmentedDetWeight_submatrix {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (Y : Matrix J J ℂ) (l r : J → ℂ) :
    ‖(Y.submatrix e e+
      Matrix.vecMulVec (fun j ↦ conj (l (e j))) (fun j ↦ conj (r (e j)))).det‖^4=
      ‖(Y+Matrix.vecMulVec (fun j ↦ conj (l j)) (fun j ↦ conj (r j))).det‖^4 := by
  have h : Y.submatrix e e+Matrix.vecMulVec (fun j ↦ conj (l (e j))) (fun j ↦ conj (r (e j)))=
      (Y+Matrix.vecMulVec (fun j ↦ conj (l j)) (fun j ↦ conj (r j))).submatrix e e := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [h,Matrix.det_submatrix_equiv_self]

set_option maxHeartbeats 3400000 in
theorem jointProjectedDetFibre_open_eq_aligned (hW : 0<W+2) (z : ℂ)
    (l r : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ)
    (hl : ∀ j,l j≠0) (hr : ∀ j,r j≠0) :
    let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
    let S := openJointScalarSupport hW (Nat.succ_pos n)
    let hS := openJointScalarSupport_pivots hW (Nat.succ_pos n)
    let L := fun p ↦ conj (l (e.symm p))
    let R := r ∘ e.symm
    let u := blockMass L
    let t := blockMass R
    let w := pathPhaseBlockAngles L R
    let A := Matrix.vecMulVec (pathPhaseAlignedAmplitude u) (pathPhaseAlignedAmplitude t)
    let T := pathPhaseAmplitudeBasis u t
    let σ := pathPhaseEntryVariance W
    (∀ j,‖w j‖<1) →
    ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^n)*jointProjectedDetFibre (W+2) S hS z l r=
      ENNReal.ofReal (Tᴴ*T).det.re*
        ∫⁻ y, ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*
          (‖pathAmplitudeExpansion u t y+z • Matrix.diagonal w‖^2+pathPhaseMixedEnergy u t z w)))*
          ENNReal.ofReal (pathPhaseDetWeight W σ u t z (A+pathAmplitudeExpansion u t y) w) := by
  intro e S hS L R u t w A T σ hw
  let hN := Nat.succ_pos n
  let d := openJointScalarEntryEquiv hW hN
  let B := jointConstraintGraphMatrix S hS l r
  let s := jointSpectralDiagonalEntries S z
  let a := pathPhaseLiftVector W (pathPhaseAlignedAmplitude u)
  let b := pathPhaseLiftVector W (pathPhaseAlignedAmplitude t)
  let J := JointSupportedEntry S
  let I := PathPhaseSupportedEntry W n
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let ν := Measure.pi (fun _ : I ↦ circularGaussian σ)
  have hu (j : Fin (n+1)) : 0<u j := by
    have h : L (j,0)≠0 := by unfold L; simpa using hl (e.symm (j,0))
    exact (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le (Finset.single_le_sum (f:=fun i : Fin (W+2) ↦ ‖L (j,i)‖^2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ 0))
  have ht (j : Fin (n+1)) : 0<t j := by
    have h : R (j,0)≠0 := hr (e.symm (j,0))
    exact (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le (Finset.single_le_sum (f:=fun i : Fin (W+2) ↦ ‖R (j,i)‖^2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ 0))
  obtain ⟨V,U,hV,hU,hL,hR,hVU⟩ := openJointScalarPhaseFrames hW l r hu ht hw
  let P := openScalarBlockDiagonal hW hN V
  let Q := openScalarBlockDiagonal hW hN U
  let G := openJointScalarRotation hW hN V U
  let B' := (G*B).submatrix d.symm id
  let s' := pathPhaseSupportedValues (z • pathPhaseAngleShift W w)
  have hP : Pᴴ*P=1 := openScalarBlockDiagonal_star_mul hW hN V hV
  have hQ : Qᴴ*Q=1 := openScalarBlockDiagonal_star_mul hW hN U hU
  have hG : Gᴴ*G=1 := openJointScalarRotation_star_mul hW hN V U (fun j ↦ mul_eq_one_comm.mp (hV j)) hU
  have hB' : (B'ᴴ*B').det≠0 := by
    have h := jointConstraintGraph_gram_det_ne_zero S hS l r
    unfold B'
    rw [gram_kernelBasis_submatrix,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Gᴴ G,hG,Matrix.one_mul]
    exact h
  let c := openJointScalarEntries hW hN
  have hc (x : I → ℂ) : c x=x ∘ d := by
    funext p
    exact piCongrLeft_complex_apply d x p
  have he (v : J → ℂ) : c (v ∘ d.symm)=v := by
    rw [hc]
    funext i
    simp
  have hAss (v : J → ℂ) :
      jointMatrixOfEntries S v=(assembleOpen (v ∘ d.symm)).submatrix e e := by
    exact (congrArg (jointMatrixOfEntries S) (he v).symm).trans
      (jointMatrixOfEntries_openJointScalarEntries hW hN (v ∘ d.symm))
  have hAss' (v : I → ℂ) :
      jointMatrixOfEntries S (c v)=(assembleOpen v).submatrix e e :=
    jointMatrixOfEntries_openJointScalarEntries hW hN v
  have hE (v : I → ℂ) : (v ∘ d) ∘ d.symm=v := by funext i; simp
  have hRange (v : I → ℂ) :
      (∃ y, B'*ᵥy=v) ↔ a ᵥ*assembleOpen v=0 ∧ assembleOpen v*ᵥb=0 := by
    let M := assembleOpen v
    have h₁ (y : JointOffPivotEntry S → ℂ) : (B'*ᵥy) ∘ d=(G*B)*ᵥy := by
      change ((G*B).submatrix d.symm (Equiv.refl (JointOffPivotEntry S))*ᵥy) ∘ d=_
      rw [Matrix.submatrix_mulVec_equiv]
      funext i
      simp
    have h₂ : (∃ y,B'*ᵥy=v) ↔ ∃ y,(G*B)*ᵥy=c v := by
      rw [hc]
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨y,(h₁ y).symm.trans (congrArg (fun f ↦ f ∘ d) hy)⟩
      · rintro ⟨y,hy⟩
        refine ⟨y,?_⟩
        rw [← h₁ y] at hy
        exact (fun h ↦ funext fun i ↦ by simpa using congrFun h (d.symm i)) hy
    have h := openJointRotatedGraph_range hW hN V U hV hU l r hl hr (c v)
    change (∃ y,(G*B)*ᵥy=c v) ↔
      (l ᵥ*P) ᵥ*jointMatrixOfEntries S (c v)=0 ∧ jointMatrixOfEntries S (c v)*ᵥ(Qᴴ*ᵥr)=0 at h
    rw [h₂,h,hL,hR,hAss',Matrix.submatrix_vecMul_equiv,Matrix.submatrix_mulVec_equiv]
    have hC (f : PathPhaseSite W n → ℂ) : (f ∘ e) ∘ e.symm=f := by funext i; simp
    rw [hC,hC]
    have hz (f : PathPhaseSite W n → ℂ) : f ∘ e=0 ↔ f=0 := by
      constructor
      · intro hf
        exact funext (fun i ↦ by simpa using congrFun hf (e.symm i))
      · rintro rfl
        rfl
    rw [hz,hz]
  change l ᵥ*P=a ∘ e at hL
  change Qᴴ*ᵥr=b ∘ e at hR
  change Pᴴ*Q=(pathPhaseAngleShift W w).submatrix e e at hVU
  have hss : (G*ᵥs) ∘ d.symm=s' := by
    have h := jointMatrixOfEntries_mulVec_openJointScalarRotation hW hN V U s
    change jointMatrixOfEntries S (G*ᵥs)=Pᴴ*jointMatrixOfEntries S s*Q at h
    have hShift : assembleOpen s'=z • pathPhaseAngleShift W w := by
      apply pathPhase_assembleOpen_supportedValues
      intro p q hpq
      simp [pathPhaseAngleShift_supported w p q hpq]
    have H : (assembleOpen ((G*ᵥs) ∘ d.symm)).submatrix e e=(assembleOpen s').submatrix e e := by
      rw [← hAss,h,jointMatrixOfEntries_spectralDiagonal S hS,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
        hVU,hShift]
      rfl
    have hA : assembleOpen ((G*ᵥs) ∘ d.symm)=assembleOpen s' := by
      ext i j
      simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using
        congrArg (fun M : Matrix _ _ ℂ ↦ M (e.symm i) (e.symm j)) H
    exact (measurableEmbedding_assembleOpen (W+2) (n+1)).injective hA
  let P' := kernelCoordinateProjection (G*B)
  let Q' := kernelCoordinateProjection B'
  let s₀ := G*ᵥs
  have hProj (x : I → ℂ) : Q'*ᵥx=(P'*ᵥ(x ∘ d)) ∘ d.symm := by
    unfold Q' B'
    rw [kernelCoordinateProjection_submatrix,Matrix.submatrix_mulVec_equiv]
    rfl
  have hNormal : directionLengthSq (s-kernelCoordinateProjection B*ᵥs)=directionLengthSq (s'-Q'*ᵥs') := by
    have hx : s' ∘ d=s₀ := by rw [← hss]; funext i; simp [s₀]
    rw [hProj,hx,← hss]
    change directionLengthSq (s-kernelCoordinateProjection B*ᵥs)=directionLengthSq ((s₀-P'*ᵥs₀) ∘ d.symm)
    rw [directionLengthSq_comp_equiv]
    exact (directionLengthSq_kernelNormal_unitary B G hG s).symm
  let F (v : J → ℂ) := ENNReal.ofReal (jointAugmentedDetWeight (jointMatrixOfEntries S v) (a ∘ e) (b ∘ e))
  have hF : Measurable F := by
    let f (v : J → ℂ) := (jointMatrixOfEntries S v,(a ∘ e,b ∘ e))
    have hf : Measurable f := (continuous_jointMatrixOfEntries S).measurable.prodMk measurable_const
    change Measurable (ENNReal.ofReal ∘ ((fun p : Matrix _ _ ℂ × JointLinePair _ ↦
      jointAugmentedDetWeight p.1 p.2.1 p.2.2) ∘ f))
    exact ENNReal.measurable_ofReal.comp (measurable_jointAugmentedDetWeight.comp hf)
  have hF₁ (y : J → ℂ) : F (G*ᵥy)=ENNReal.ofReal (jointAugmentedDetWeight (jointMatrixOfEntries S y) l r) := by
    unfold F
    rw [jointMatrixOfEntries_mulVec_openJointScalarRotation,← hL,← hR]
    exact congrArg ENNReal.ofReal (jointAugmentedDetWeight_submatrix_unitary _ P Q hP hQ l r)
  let f (x : J → ℂ) := F (P'*ᵥ(x-s₀))
  have hf : Measurable f := hF.comp (continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).measurable
  have hc' : MeasurePreserving c ν μ :=
    measurePreserving_piCongrLeft (fun _ : J ↦ circularGaussian σ) d.symm
  have hI : (∫⁻ x, ENNReal.ofReal (jointAugmentedDetWeight
      (jointMatrixOfEntries S (kernelCoordinateProjection B*ᵥ(x-s))) l r) ∂μ)=
      ∫⁻ x, ENNReal.ofReal (‖(assembleOpen (Q'*ᵥ(x-s'))+pathPhaseLiftMatrix W A).det‖^4) ∂ν := by
    calc
      _=∫⁻ x,F (G*ᵥ(kernelCoordinateProjection B*ᵥ(x-s))) ∂μ :=
        lintegral_congr fun x ↦ (hF₁ _).symm
      _=∫⁻ x,f x ∂μ := lintegral_kernelCoordinateProjection_rotate σ B G hG s hF
      _=∫⁻ x,f (c x) ∂ν := (hc'.lintegral_comp hf).symm
      _=_ := by
        apply lintegral_congr
        intro x
        unfold f F jointAugmentedDetWeight
        have h (x : I → ℂ) : (x-s') ∘ d=c x-s₀ := by
          rw [hc,← hss]
          funext i
          simp [s₀]
        rw [hProj,h,hAss]
        have ha (p : PathPhaseSite W n) : conj (a p)=a p := by
          by_cases h : p.2=0 <;> simp [a,pathPhaseLiftVector,pathPhaseAlignedAmplitude,h]
        have hb (p : PathPhaseSite W n) : conj (b p)=b p := by
          by_cases h : p.2=0 <;> simp [b,pathPhaseLiftVector,pathPhaseAlignedAmplitude,h]
        let Z := assembleOpen ((P'*ᵥ(c x-s₀)) ∘ d.symm)
        have hDet := jointAugmentedDetWeight_submatrix e Z a b
        have hOuter : Matrix.vecMulVec (fun j ↦ conj (a j)) (fun j ↦ conj (b j))=pathPhaseLiftMatrix W A := by
          simp only [ha,hb]
          exact (pathPhaseLiftMatrix_vecMulVec W (pathPhaseAlignedAmplitude u) (pathPhaseAlignedAmplitude t)).symm
        exact congrArg ENNReal.ofReal (hDet.trans (by rw [hOuter]))
  have hσ : 0<σ := pathPhaseEntryVariance_pos W
  have hWidth (r : ℝ) : -r/(2*(σ:ℝ))=-(3*(W+2:ℝ))*r := by
    rw [show 2*(σ:ℝ)=(3*(W+2:ℝ))⁻¹ from two_mul_pathPhaseEntryVariance W]
    simp only [div_inv_eq_mul]
    ring
  have h := lintegral_pathPhaseAlignedFibre hσ u t hu ht B' hB' hRange w (fun i ↦ (hw i).le) z A
  simp only [hWidth] at h
  unfold jointProjectedDetFibre
  simp only [entryLaw_eq_circularGaussian,Nat.cast_add,Nat.cast_ofNat]
  change ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^n)*
    (ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*directionLengthSq (s-kernelCoordinateProjection B*ᵥs)))*
      ∫⁻ x, ENNReal.ofReal (jointAugmentedDetWeight (jointMatrixOfEntries S
        (kernelCoordinateProjection B*ᵥ(x-s))) l r) ∂μ)=_
  rw [hNormal,hI]
  exact h

end NHBandPoisson
