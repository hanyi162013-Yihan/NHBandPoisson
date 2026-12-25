module

public import NHBandPoisson.CrossoverArcOrdinaryPinJacobian
public import NHBandPoisson.CrossoverArcRestrictionPinnedChart
public import NHBandPoisson.CircularGaussianShiftLikelihood

/-! Diagonal Gaussian coordinates transport the solved restriction
charts to the corresponding ordinary spectral charts. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l
local notation "D" => DirectedEntry W l

def crossoverArcDiagonalSampleOffset (δ : I→ℂ) (j : D) : ℂ :=
  if j.val.1=j.val.2 then δ j.val.1 else 0

theorem assemble_add_crossoverArcDiagonalSampleOffset (x : D→ℂ) (δ : I→ℂ) :
    assemble (x+crossoverArcDiagonalSampleOffset δ)=assemble x+Matrix.diagonal δ := by
  ext j k
  by_cases hjk : j=k
  · subst k
    simp [assemble,crossoverArcDiagonalSampleOffset,show Adjacent j.1 j.1 from Or.inl rfl]
  · simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ hjk,add_zero]
    by_cases h : Adjacent j.1 k.1 <;> simp [assemble,crossoverArcDiagonalSampleOffset,hjk,h]

theorem addPinDiagonal_assemble_insertPinnedRow
    (i : I) (y : RowOffPin (crossoverArcDiagonalCoordinate i)→ℂ) (t : ℂ) :
    addPinDiagonal (assemble (insertPinnedRow (crossoverArcDiagonalCoordinate i) (y,0))) i t=
      assemble (insertPinnedRow (crossoverArcDiagonalCoordinate i) (y,t)) := by
  let p := crossoverArcDiagonalCoordinate i
  ext j k
  by_cases h : Adjacent j.1 k.1
  · by_cases he : (⟨(j,k),h⟩ : D)=p
    · have hPair : (j,k)=(i,i) := congrArg Subtype.val he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hPair
      simp [assemble,h,addPinDiagonal,crossoverArcDiagonalCoordinate,insertPinnedRow]
    · have hjk : ¬(i=j ∧ i=k) := fun hh ↦ he (Subtype.ext
        (Prod.ext hh.1.symm hh.2.symm))
      simp [assemble,h,addPinDiagonal,Matrix.single_apply_of_ne _ _ _ _ _ hjk,insertPinnedRow,he,p]
  · have hjk : ¬(i=j ∧ i=k) := fun ⟨hj,hk⟩ ↦ h (hj ▸ hk ▸ Or.inl rfl)
    simp [assemble,h,addPinDiagonal,Matrix.single_apply_of_ne _ _ _ _ _ hjk]

theorem assemble_crossoverArcShift_offPin (i : I) (δ : I→ℂ)
    (y : RowOffPin (crossoverArcDiagonalCoordinate i)→ℂ) (t : ℂ) :
    let p := crossoverArcDiagonalCoordinate i
    let e := crossoverArcDiagonalSampleOffset δ
    let z (j : RowOffPin p) := y j+e j
    assemble (insertPinnedRow p (z,t+δ i))=assemble (insertPinnedRow p (y,t))+Matrix.diagonal δ := by
  intro p e z
  have hVec : insertPinnedRow p (z,t+δ i)=insertPinnedRow p (y,t)+e := by
    funext j
    by_cases hj : j=p
    · subst j
      simp [p,e,crossoverArcDiagonalCoordinate,crossoverArcDiagonalSampleOffset,insertPinnedRow]
    · simp [z,insertPinnedRow,hj]
  rw [hVec]
  exact assemble_add_crossoverArcDiagonalSampleOffset _ _

set_option maxHeartbeats 2500000 in
theorem crossoverArcOrdinaryPin_solves_shifted_restriction
    (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε s σ u : ℂ) (i : I)
    (y : RowOffPin (crossoverArcDiagonalCoordinate i)→ℂ) :
    let j := crossoverArcDiagonalCoordinate i
    let δ := crossoverArcOrdinaryPinOffset U V H η ε s σ u
    let z (k : RowOffPin j) := y k+crossoverArcDiagonalSampleOffset δ k
    let A₀ := assemble (insertPinnedRow j (y,0))
    let B₀ := assemble (insertPinnedRow j (z,0))
    let A := crossoverArcRestrictionMatrix U V A₀ H η ε s σ u
    let B := crossoverArcRestrictionMatrix Finset.univ Finset.univ B₀
      (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u
    let c := (principalMinor A i).det
    let d := crossoverArcRestrictionPinnedDiagonal U V A₀ H η ε s σ u i
    let e := crossoverArcRestrictionPinnedDiagonal Finset.univ Finset.univ B₀
      (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u i
    (principalMinor B i).det=c ∧
      (c≠0 → e=d+δ i ∧
        addPinDiagonal B₀ i e=crossoverArcOrdinaryPinMatrix U V (addPinDiagonal A₀ i d) H η ε s σ u) := by
  intro j δ z A₀ B₀ A B c d e
  have h₀ : addPinDiagonal B₀ i (δ i)=crossoverArcOrdinaryPinMatrix U V A₀ H η ε s σ u := by
    unfold B₀ crossoverArcOrdinaryPinMatrix
    rw [addPinDiagonal_assemble_insertPinnedRow]
    simpa only [zero_add] using assemble_crossoverArcShift_offPin i δ y 0
  have hB : addPinDiagonal B i (δ i)=A := by
    unfold B A
    rw [← crossoverArcRestrictionMatrix_addPinDiagonal,h₀,crossoverArcOrdinaryPin_pencilMatrix_eq]
  have hc : (principalMinor B i).det=c := by
    unfold c
    rw [← hB,principalMinor_addPinDiagonal]
  refine ⟨hc,fun hc₀ ↦ ?_⟩
  let p := crossoverArcRestrictionPencilPolynomial U V A₀ H η ε s σ
  let q (X : M) := crossoverArcRestrictionPencilPolynomial Finset.univ Finset.univ X
    (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0
  have hEval : p.eval u=δ i*c+(q B₀).eval u := by
    have h := eval_crossoverArcRestrictionPencil_addPinDiagonal Finset.univ Finset.univ
      (Finset.Subset.refl _) B₀ (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u i (δ i)
    change (q (addPinDiagonal B₀ i (δ i))).eval u=δ i*(principalMinor B i).det+(q B₀).eval u at h
    rw [hc] at h
    have heval : (q (addPinDiagonal B₀ i (δ i))).eval u=p.eval u := by
      unfold q p
      rw [eval_crossoverArcRestrictionPencilPolynomial _ _ (Finset.Subset.refl _),
        eval_crossoverArcRestrictionPencilPolynomial U V hVU,
        crossoverArcRestrictionMatrix_addPinDiagonal]
      exact congrArg Matrix.det hB
    exact heval.symm.trans h
  have he : e=d+δ i := by
    change -(q B₀).eval u/(principalMinor B i).det=-(p.eval u)/c+δ i
    rw [hc,hEval]
    field_simp [hc₀]
    ring
  refine ⟨he,?_⟩
  unfold B₀ A₀ crossoverArcOrdinaryPinMatrix
  rw [addPinDiagonal_assemble_insertPinnedRow,addPinDiagonal_assemble_insertPinnedRow,he]
  exact assemble_crossoverArcShift_offPin i δ y d

def crossoverArcOrdinaryPinLikelihood (δ : I→ℂ) (X : M) : ℝ≥0∞ :=
  ∏ j : D,circularGaussianShiftLikelihood ((6*(W:ℝ≥0))⁻¹)
    (-(crossoverArcDiagonalSampleOffset δ j)) (X j.val.1 j.val.2)

theorem measurable_crossoverArcOrdinaryPinLikelihood {B : Type*} [MeasurableSpace B]
    (δ : B→I→ℂ) (X : B→M) (hδ : ∀ i,Measurable (fun b ↦ δ b i)) (hX : Measurable X) :
    Measurable (fun b ↦ crossoverArcOrdinaryPinLikelihood (δ b) (X b)) := by
  unfold crossoverArcOrdinaryPinLikelihood
  apply Finset.measurable_fun_prod
  intro j _
  let a (b : B) := -(crossoverArcDiagonalSampleOffset (δ b) j)
  let z (b : B) := X b j.val.1 j.val.2
  have ha : Measurable a := by
    unfold a crossoverArcDiagonalSampleOffset
    split
    · exact (hδ _).neg
    · exact measurable_const
  have hz : Measurable z := Matrix.measurable_apply.comp hX
  change Measurable (fun b ↦ circularGaussianShiftLikelihood ((6*(W:ℝ≥0))⁻¹) (a b) (z b))
  unfold circularGaussianShiftLikelihood
  exact (Real.continuous_exp.measurable.comp
    (((hz.norm.pow_const 2).sub ((hz.add ha).norm.pow_const 2)).div_const _)).ennreal_ofReal

theorem continuous_crossoverArcOrdinaryPinOffset (U V : Finset I) (H η : I→ℂ)
    (ε s σ : ℂ) : Continuous (fun u ↦ crossoverArcOrdinaryPinOffset U V H η ε s σ u) := by
  apply continuous_pi
  intro i
  unfold crossoverArcOrdinaryPinOffset
  exact continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))

theorem lintegral_crossoverArc_offPin_shift (hW : 0<W) (i : I) (δ : I→ℂ)
    (F : (RowOffPin (crossoverArcDiagonalCoordinate i)→ℂ)→ℝ≥0∞) (hF : Measurable F) :
    let j := crossoverArcDiagonalCoordinate i
    let γ := ((6*(W:ℝ≥0))⁻¹)
    let ν := Measure.pi (fun _ : RowOffPin j ↦ entryLaw W)
    let e (k : RowOffPin j) := crossoverArcDiagonalSampleOffset δ k
    (∫⁻ y,F (y+e) ∂ν)=
      ∫⁻ y,(∏ k : RowOffPin j,circularGaussianShiftLikelihood γ (-e k) (y k))*F y ∂ν := by
  intro j γ ν e
  have hγ : 0<γ := by
    have hW' : (0:ℝ≥0)<W := by exact_mod_cast hW
    exact inv_pos.mpr (by positivity)
  have hMap : Measurable (fun y : RowOffPin j→ℂ ↦ y+e) := by
    apply Measurable.of_eval
    intro k
    exact (measurable_pi_apply k).add measurable_const
  have hLik : Measurable (fun y : RowOffPin j→ℂ ↦
      ∏ k : RowOffPin j,circularGaussianShiftLikelihood γ (-e k) (y k)) :=
    Finset.measurable_fun_prod _ fun k _ ↦
      (measurable_circularGaussianShiftLikelihood γ (-e k)).comp (measurable_pi_apply k)
  have hMeasure : ν.map (fun y ↦ y+e)=ν.withDensity
      (fun y ↦ ∏ k : RowOffPin j,circularGaussianShiftLikelihood γ (-e k) (y k)) := by
    unfold ν
    simp_rw [entryLaw_eq_circularGaussian]
    have he (y : RowOffPin j→ℂ) : y-(-e)=y+e := sub_neg_eq_add _ _
    simpa only [he,Pi.neg_apply] using map_pi_circularGaussian_sub_eq_withDensity hγ (-e)
  rw [← lintegral_map hF hMap,hMeasure,lintegral_withDensity_eq_lintegral_mul _ hLik hF]
  rfl

theorem crossoverArcOrdinaryPinLikelihood_split (i : I) (δ : I→ℂ)
    (y : RowOffPin (crossoverArcDiagonalCoordinate i)→ℂ) (t : ℂ) :
    let j := crossoverArcDiagonalCoordinate i
    let γ := ((6*(W:ℝ≥0))⁻¹)
    crossoverArcOrdinaryPinLikelihood δ (assemble (insertPinnedRow j (y,t)))=
      (∏ k : RowOffPin j,circularGaussianShiftLikelihood γ
        (-(crossoverArcDiagonalSampleOffset δ k)) (y k))*circularGaussianShiftLikelihood γ (-δ i) t := by
  intro j γ
  let F (k : D) := circularGaussianShiftLikelihood γ (-(crossoverArcDiagonalSampleOffset δ k))
    (insertPinnedRow j (y,t) k)
  have hEntry (k : D) : (assemble (insertPinnedRow j (y,t))) k.val.1 k.val.2=
      insertPinnedRow j (y,t) k := by
    simp [assemble,k.property]
  unfold crossoverArcOrdinaryPinLikelihood
  simp_rw [hEntry]
  change (∏ k,F k)=_
  rw [← Finset.prod_erase_mul _ F (Finset.mem_univ j)]
  have hPin : F j=circularGaussianShiftLikelihood γ (-δ i) t := by
    simp [F,insertPinnedRow,j,crossoverArcDiagonalCoordinate,crossoverArcDiagonalSampleOffset]
  have hErase : Finset.univ.erase j=Finset.univ.filter (fun k : D ↦ k≠j) := by ext k; simp
  rw [hPin,hErase,← Finset.prod_subtype_eq_prod_filter (s:=Finset.univ) (p:=fun k : D ↦ k≠j)]
  apply congrArg (fun x : ℝ≥0∞ ↦ x*circularGaussianShiftLikelihood γ (-δ i) t)
  rw [Finset.subtype_univ]
  exact Finset.prod_congr rfl fun k _ ↦ by unfold F; rw [insertPinnedRow,dite_eq_left k.property]

end NHBandPoisson
