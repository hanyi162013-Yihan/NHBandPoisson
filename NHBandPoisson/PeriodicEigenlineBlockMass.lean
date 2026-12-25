module

public import NHBandPoisson.OrderedEigenlineReindex
public import NHBandPoisson.ProfileIntensity
public import NHBandPoisson.RingBlockRotation

/-! Cyclic stationarity gives exact uniform expected block mass for
each ordered right eigenline, jointly with its eigenvalue. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W L : ℕ}

theorem markedBlockMass_ringBlockRotation [NeZero L] (P : BandMatrix W L) (a b : Fin L) :
    markedBlockMass (P.submatrix (ringBlockRotation W a) (ringBlockRotation W a)) b=
      markedBlockMass P (b+a) := rfl

theorem markedBlockMass_orderedRightLine_nonneg_le_one (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) (b : Fin L) :
    0≤markedBlockMass (orderedRightLine A j) b ∧ markedBlockMass (orderedRightLine A j) b≤1 := by
  by_cases h : A.charpoly.Separable
  · obtain ⟨v,hv,_,hP⟩ := orderedRightLine_spec h j
    rw [hP,markedBlockMass_lineProjector]
    have h₀ (c : Fin L) : 0≤blockMass v c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨h₀ b,?_⟩
    rw [← hv]
    exact Finset.single_le_sum (fun c _ ↦ h₀ c) (Finset.mem_univ b)
  · simp [orderedRightLine,h,markedBlockMass]

theorem sum_markedBlockMass_orderedRightLine_eq_one {A : BandMatrix W L}
    (hA : A.charpoly.Separable) (j : Fin (Fintype.card (Site W L))) :
    (∑ b,markedBlockMass (orderedRightLine A j) b)=1 := by
  obtain ⟨v,hv,_,hP⟩ := orderedRightLine_spec hA j
  simp only [hP,markedBlockMass_lineProjector]
  exact hv

def rightEigenlineWindowBlockMass (U : Set ℂ) (j : Fin (Fintype.card (Site W L))) (b : Fin L)
    (A : BandMatrix W L) : ℝ :=
  U.indicator (1:ℂ→ℝ) (orderedEigenvalues A j)*markedBlockMass (orderedRightLine A j) b

theorem integrable_rightEigenlineWindowBlockMass
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] {U : Set ℂ} (hU : MeasurableSet U)
    (j : Fin (Fintype.card (Site W L))) (b : Fin L) :
    Integrable (rightEigenlineWindowBlockMass U j b) μ := by
  have hMeas : Measurable (rightEigenlineWindowBlockMass U j b) :=
    ((measurable_const.indicator hU).comp (measurable_orderedEigenvalues.eval (a:=j))).mul
      ((continuous_markedBlockMass b).measurable.comp (measurable_orderedRightLine j))
  apply Integrable.of_bound hMeas.aestronglyMeasurable 1
  apply ae_of_all
  intro A
  unfold rightEigenlineWindowBlockMass
  obtain ⟨h₀,h₁⟩ := markedBlockMass_orderedRightLine_nonneg_le_one A j b
  by_cases h : orderedEigenvalues A j∈U
  · rw [indicator_of_mem h,Pi.one_apply,one_mul,Real.norm_of_nonneg h₀]
    exact h₁
  · rw [indicator_of_notMem h,zero_mul,norm_zero]
    exact zero_le_one

theorem integral_rightEigenlineWindowBlockMass_rotation [NeZero L] {U : Set ℂ}
    (hU : MeasurableSet U) (j : Fin (Fintype.card (Site W L))) (a b : Fin L) :
    (∫ A,rightEigenlineWindowBlockMass U j b A ∂matrixLaw W L)=
      ∫ A,rightEigenlineWindowBlockMass U j (b+a) A ∂matrixLaw W L := by
  let e := ringBlockRotation W a
  let T (A : BandMatrix W L) := A.submatrix e e
  let μ := matrixLaw W L
  let f := rightEigenlineWindowBlockMass U j b
  have hT : MeasurePreserving T μ μ :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_blockRotation W a⟩
  have hMap : (∫ A,f A ∂μ)=∫ A,f (T A) ∂μ := by
    have hI := integrable_rightEigenlineWindowBlockMass μ hU j b
    calc
      _=∫ A,f A ∂μ.map T := by rw [hT.map_eq]
      _=_ := integral_map hT.measurable.aemeasurable (hT.map_eq.symm ▸ hI.aestronglyMeasurable)
  rw [hMap]
  apply integral_congr_ae
  apply ae_of_all
  intro A
  change U.indicator (1:ℂ→ℝ) (orderedEigenvalues (A.submatrix e e) j)*
      markedBlockMass (orderedRightLine (A.submatrix e e) j) b=
    rightEigenlineWindowBlockMass U j (b+a) A
  rw [orderedEigenvalues_eq_of_charpoly_eq (charpoly_submatrix_siteEquiv A e),
    orderedRightLine_submatrix_siteEquiv,markedBlockMass_ringBlockRotation]
  rfl

theorem integral_rightEigenlineWindowBlockMass_eq_uniform
    (hW : 0<W) (hL : 0<L) {U : Set ℂ} (hU : MeasurableSet U)
    (j : Fin (Fintype.card (Site W L))) (b : Fin L) :
    (∫ A,rightEigenlineWindowBlockMass U j b A ∂matrixLaw W L)=
      (matrixLaw W L).real {A | orderedEigenvalues A j∈U}/(L:ℝ) := by
  let : NeZero L := ⟨hL.ne'⟩
  let μ := matrixLaw W L
  let f (b : Fin L) := rightEigenlineWindowBlockMass U j b
  let E := {A : BandMatrix W L | orderedEigenvalues A j∈U}
  let m (b : Fin L) := ∫ A,f b A ∂μ
  have hConst (c : Fin L) : m c=m b := by
    have h₁ := integral_rightEigenlineWindowBlockMass_rotation hU j c 0
    have h₂ := integral_rightEigenlineWindowBlockMass_rotation hU j b 0
    simpa only [zero_add] using h₁.symm.trans h₂
  have hS : (∑ c,m c)=μ.real E := by
    rw [← integral_finsetSum _ (fun c _ ↦ integrable_rightEigenlineWindowBlockMass μ hU j c)]
    have he : (fun A ↦ ∑ c,f c A)=ᵐ[μ] E.indicator (1:BandMatrix W L→ℝ) := by
      filter_upwards [ae_charpoly_separable (ℓ:=L) hW] with A hA
      change (∑ c : Fin L,U.indicator (1:ℂ→ℝ) (orderedEigenvalues A j)*markedBlockMass (orderedRightLine A j) c)=_
      rw [← Finset.mul_sum,sum_markedBlockMass_orderedRightLine_eq_one hA,mul_one]
      rfl
    rw [integral_congr_ae he,integral_indicator]
    · simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]
    · exact (measurable_orderedEigenvalues.eval (a:=j)) hU
  have hM : (L:ℝ)*m b=μ.real E := by
    calc
      _=∑ c,m b := by simp [Finset.sum_const,nsmul_eq_mul]
      _=∑ c,m c := Finset.sum_congr rfl fun c _ ↦ (hConst c).symm
      _=_ := hS
  exact (eq_div_iff (by exact_mod_cast hL.ne')).mpr ((mul_comm (m b) _).trans hM)

end NHBandPoisson
