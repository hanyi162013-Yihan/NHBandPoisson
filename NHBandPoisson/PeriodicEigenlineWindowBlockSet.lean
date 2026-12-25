module

public import NHBandPoisson.PeriodicEigenlineBlockMass
public import NHBandPoisson.SpectralDiskCount

/-! The total eigenline mass on a set of blocks has expectation
proportional to the size of that set. This controls all eigenlines
in a spectral window simultaneously through a Markov bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

def rightEigenlineWindowBlockSetMass (U : Set ℂ) (S : Finset (Fin L))
    (A : BandMatrix W L) : ℝ :=
  ∑ j,∑ b ∈ S,rightEigenlineWindowBlockMass U j b A

theorem rightEigenlineWindowBlockMass_nonneg (U : Set ℂ)
    (j : Fin (Fintype.card (Site W L))) (b : Fin L) (A : BandMatrix W L) :
    0≤rightEigenlineWindowBlockMass U j b A := by
  unfold rightEigenlineWindowBlockMass
  apply mul_nonneg _ (markedBlockMass_orderedRightLine_nonneg_le_one A j b).1
  by_cases h : orderedEigenvalues A j∈U <;> simp [h]

theorem rightEigenlineWindowBlockSetMass_nonneg (U : Set ℂ) (S : Finset (Fin L))
    (A : BandMatrix W L) : 0≤rightEigenlineWindowBlockSetMass U S A :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun b _ ↦ rightEigenlineWindowBlockMass_nonneg U j b A

theorem integrable_rightEigenlineWindowBlockSetMass
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] {U : Set ℂ} (hU : MeasurableSet U) (S : Finset (Fin L)) :
    Integrable (rightEigenlineWindowBlockSetMass U S) μ := by
  apply integrable_finsetSum
  intro j _
  exact integrable_finsetSum _ fun b _ ↦ integrable_rightEigenlineWindowBlockMass μ hU j b

theorem integral_rightEigenlineWindowBlockSetMass (hW : 0<W) (hL : 0<L)
    {U : Set ℂ} (hU : MeasurableSet U) (S : Finset (Fin L)) :
    (∫ A,rightEigenlineWindowBlockSetMass U S A ∂matrixLaw W L)=
      (S.card/(L:ℝ))*(∫ A : BandMatrix W L,(eigenvalueCountIn A U:ℝ) ∂matrixLaw W L) := by
  let μ := matrixLaw W L
  let E (j : Fin (Fintype.card (Site W L))) := {A : BandMatrix W L | orderedEigenvalues A j∈U}
  have hE (j : Fin (Fintype.card (Site W L))) : MeasurableSet (E j) :=
    (measurable_orderedEigenvalues.eval (a:=j)) hU
  have hInt j : Integrable ((E j).indicator (1:BandMatrix W L→ℝ)) μ :=
    (integrable_const _).indicator (hE j)
  have hCount :
      (∫ A : BandMatrix W L,(eigenvalueCountIn A U:ℝ) ∂μ)=∑ j,μ.real (E j) := by
    have he (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) :
        U.indicator (fun _ ↦ (1:ℝ)) (orderedEigenvalues A j)=(E j).indicator (1:BandMatrix W L→ℝ) A := by
      by_cases h : orderedEigenvalues A j∈U <;> simp [E,h]
    simp_rw [eigenvalueCountIn_cast_eq_sum,he]
    rw [integral_finsetSum _ (fun j _ ↦ hInt j)]
    apply Finset.sum_congr rfl
    intro j _
    change (∫ A,(E j).indicator (1:BandMatrix W L→ℝ) A ∂μ)=_
    simp only [integral_indicator (hE j),Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]
  have hCell (j : Fin (Fintype.card (Site W L))) :
      (∫ A,∑ b∈S,rightEigenlineWindowBlockMass U j b A ∂μ)=(S.card/(L:ℝ))*μ.real (E j) := by
    rw [integral_finsetSum _ (fun b _ ↦ integrable_rightEigenlineWindowBlockMass μ hU j b)]
    calc
      _=∑ _b∈S,μ.real (E j)/(L:ℝ) := by
        apply Finset.sum_congr rfl
        intro b _
        exact integral_rightEigenlineWindowBlockMass_eq_uniform hW hL hU j b
      _=_ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
  change (∫ A,∑ j,∑ b∈S,rightEigenlineWindowBlockMass U j b A ∂μ)=_
  rw [integral_finsetSum _
    (fun j _ ↦ integrable_finsetSum _ fun b _ ↦ integrable_rightEigenlineWindowBlockMass μ hU j b),hCount,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ hCell j)

def rightWindowEigenvectorBlockSetMassGT (U : Set ℂ) (S : Finset (Fin L)) (ε : ℝ)
    (A : BandMatrix W L) : Prop :=
  ∃ z∈U,∃ v : BandVector W L,totalMass v=1 ∧ RightEigenpair A z v ∧ ε<∑ b∈S,blockMass v b

theorem rightWindowEigenvectorBlockSetMassGT_le_sum
    {A : BandMatrix W L} (hA : A.charpoly.Separable) {U : Set ℂ} {S : Finset (Fin L)} {ε : ℝ}
    (h : rightWindowEigenvectorBlockSetMassGT U S ε A) :
    ε≤rightEigenlineWindowBlockSetMass U S A := by
  obtain ⟨z,hz,v,hv,hPair,hMass⟩ := h
  have hRoot := (exists_unit_rightEigenpair_iff_isRoot A z).mp ⟨v,hv,hPair⟩
  obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).mp
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot)
  obtain ⟨w,hw,hwE,hwP⟩ := orderedRightLine_spec hA j
  have hProj : orderedRightLine A j=lineProjector v :=
    hwP.trans (rightEigenpair_lineProjector_unique hA hw hv (hj ▸ hwE) hPair)
  have hWeight b : rightEigenlineWindowBlockMass U j b A=blockMass v b := by
    rw [rightEigenlineWindowBlockMass,hj,indicator_of_mem hz,Pi.one_apply,one_mul,hProj,markedBlockMass_lineProjector]
  have hSum : (∑ b∈S,blockMass v b)≤rightEigenlineWindowBlockSetMass U S A := by
    simp_rw [← hWeight]
    apply Finset.single_le_sum _ (Finset.mem_univ j)
    exact fun j _ ↦ Finset.sum_nonneg fun b _ ↦ rightEigenlineWindowBlockMass_nonneg U j b A
  exact hMass.le.trans hSum

theorem measureReal_rightWindowEigenvectorBlockSetMassGT_le (hW : 0<W) (hL : 0<L)
    {U : Set ℂ} (hU : MeasurableSet U) (S : Finset (Fin L)) {ε : ℝ} (hε : 0<ε) :
    (matrixLaw W L).real {A | rightWindowEigenvectorBlockSetMassGT U S ε A} ≤
      ((S.card/(L:ℝ))*(∫ A : BandMatrix W L,(eigenvalueCountIn A U:ℝ) ∂matrixLaw W L))/ε := by
  let μ := matrixLaw W L
  let F := rightEigenlineWindowBlockSetMass (W:=W) U S
  have hCover : ∀ᵐ A ∂μ,rightWindowEigenvectorBlockSetMassGT U S ε A → ε≤F A :=
    (ae_charpoly_separable hW).mono fun _ hA h ↦ rightWindowEigenvectorBlockSetMassGT_le_sum hA h
  have hBound : ε * μ.real {A | ε≤F A} ≤ ∫ A,F A ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (rightEigenlineWindowBlockSetMass_nonneg U S))
      (integrable_rightEigenlineWindowBlockSetMass μ hU S) ε
  have hLe : μ.real {A | rightWindowEigenvectorBlockSetMassGT U S ε A}≤μ.real {A | ε≤F A} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hCover)
  rw [integral_rightEigenlineWindowBlockSetMass hW hL hU S] at hBound
  exact hLe.trans ((le_div_iff₀ hε).mpr ((mul_comm _ _).trans_le hBound))

end NHBandPoisson
