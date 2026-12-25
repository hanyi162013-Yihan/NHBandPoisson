module

public import NHBandPoisson.OpenGapDiagonalMoment
public import NHBandPoisson.IndependentEntryObservables

/-! The effective forward bond across a gap depends only on rows from
the retained block on its left through the last block of that gap. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def openGapRowGroup (g : Fin (n+1) → ℕ) (b : Fin (openGapCells g)) : Fin (n+1) :=
  Sum.elim id Sigma.fst ((openGapBlockEquiv g).symm b)

@[simp] theorem openGapRowGroup_kept (g : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    openGapRowGroup g (openGapKept g b)=b := by
  simp only [openGapRowGroup,openGapKept,Equiv.symm_apply_apply,Sum.elim_inl,id_eq]

@[simp] theorem openGapRowGroup_internal (g : Fin (n+1) → ℕ) (b : Fin (n+1)) (i : Fin (g b)) :
    openGapRowGroup g (openGapInterior g b i)=b := by
  simp only [openGapRowGroup,openGapInterior,Equiv.symm_apply_apply,Sum.elim_inr]

theorem openForwardBlock_gapCompressed_eq_of_rows (g : Fin (n+1) → ℕ)
    (A B : BandMatrix W (openGapCells g)) (hA : openPathSupportedMatrix A) (hB : openPathSupportedMatrix B)
    (e : Fin n) (he : ∀ i j, openGapRowGroup g i.1=e.castSucc → A i j=B i j) :
    openForwardBlock (openGapCompressed g A) e=openForwardBlock (openGapCompressed g B) e := by
  by_cases h : 0<g e.castSucc
  · rw [openForwardBlock_gapCompressed_nonempty g A hA e h,
      openForwardBlock_gapCompressed_nonempty g B hB e h]
    have hEnt : openGapForwardEntrance g A e h=openGapForwardEntrance g B e h := by
      ext i j
      apply he
      exact openGapRowGroup_kept g _
    have hExt : openGapForwardExit g A e h=openGapForwardExit g B e h := by
      ext i j
      apply he
      exact openGapRowGroup_internal g _ _
    have hInt : openGapInternalMatrix g A e.castSucc=openGapInternalMatrix g B e.castSucc := by
      ext i j
      apply he
      exact openGapRowGroup_internal g _ _
    rw [hEnt,hExt,openGapForwardInternal,openGapForwardInternal,hInt]
  · have he0 : g e.castSucc=0 := Nat.eq_zero_of_not_pos h
    rw [openForwardBlock_gapCompressed_empty g A hA e he0,openForwardBlock_gapCompressed_empty g B hB e he0]
    ext i j
    apply he
    exact openGapRowGroup_kept g _

abbrev OpenGapRowEntry (W : ℕ) (g : Fin (n+1) → ℕ) (e : Fin n) :=
  {j : OpenDirectedEntry W (openGapCells g) // openGapRowGroup g j.val.1.1=e.castSucc}

def openGapRowEntryEmbedding (W : ℕ) (g : Fin (n+1) → ℕ) (e : Fin n) :
    OpenGapRowEntry W g e ↪ OpenDirectedEntry W (openGapCells g) :=
  Function.Embedding.subtype _

theorem disjoint_openGapRowEntryEmbedding (W : ℕ) (g : Fin (n+1) → ℕ) (e f : Fin n) (h : e≠f) :
    Disjoint (Set.range (openGapRowEntryEmbedding W g e)) (Set.range (openGapRowEntryEmbedding W g f)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  apply h
  apply Fin.ext
  have hEq := congrArg (fun x : OpenDirectedEntry W (openGapCells g) ↦ openGapRowGroup g x.val.1.1) hj
  change openGapRowGroup g j.val.val.1.1=openGapRowGroup g i.val.val.1.1 at hEq
  rw [j.property,i.property] at hEq
  exact congrArg (Fin.val : Fin (n+1) → ℕ) hEq.symm

def openGapRowEntryExtend (g : Fin (n+1) → ℕ) (e : Fin n) (x : OpenGapRowEntry W g e → ℂ)
    (j : OpenDirectedEntry W (openGapCells g)) : ℂ :=
  if h : openGapRowGroup g j.val.1.1=e.castSucc then x ⟨j,h⟩ else 0

theorem measurable_openGapRowEntryExtend (W : ℕ) (g : Fin (n+1) → ℕ) (e : Fin n) :
    Measurable (openGapRowEntryExtend (W := W) g e) := by
  apply Measurable.of_eval
  intro j
  by_cases h : openGapRowGroup g j.val.1.1=e.castSucc
  · simpa only [openGapRowEntryExtend,dite_eq_left h] using
      (measurable_pi_apply (⟨j,h⟩ : OpenGapRowEntry W g e))
  · simpa only [openGapRowEntryExtend,dite_eq_right h] using
      (measurable_const (a := (0 : ℂ)) : Measurable (fun _ : OpenGapRowEntry W g e → ℂ ↦ (0 : ℂ)))

theorem measurable_openGapBondFactor (W : ℕ) (g : Fin (n+1) → ℕ) (z : ℂ) (p : ℝ) (e : Fin n) :
    Measurable (fun A : BandMatrix W (openGapCells g) ↦
      squareMassPower p (openForwardBlock (openGapCompressed g (shiftedBandMatrix A z)) e)) :=
  (measurable_squareMassPower p).comp ((continuous_id.matrix_submatrix _ _).measurable.comp
    ((measurable_openGapCompressed W g).comp (continuous_shiftedBandMatrix z).measurable))

/-- The effective forward bonds have independent moments because the
Gaussian row groups feeding distinct forward bonds are disjoint. -/
theorem lintegral_openGapBondProduct_eq (W : ℕ) (g : Fin (n+1) → ℕ) (z : ℂ) (p : ℝ) :
    (∫⁻ A, openGapBondProduct g p (shiftedBandMatrix A z) ∂openMatrixLaw W (openGapCells g)) =
      ∏ e : Fin n, ∫⁻ A, squareMassPower p
        (openForwardBlock (openGapCompressed g (shiftedBandMatrix A z)) e) ∂openMatrixLaw W (openGapCells g) := by
  classical
  let μ := openSampleLaw W (openGapCells g)
  let E := openGapRowEntryEmbedding W g
  let F (e : Fin n) (A : BandMatrix W (openGapCells g)) :=
    squareMassPower p (openForwardBlock (openGapCompressed g (shiftedBandMatrix A z)) e)
  let f (e : Fin n) (x : OpenGapRowEntry W g e → ℂ) :=
    F e (assembleOpen (openGapRowEntryExtend g e x))
  have hF (e : Fin n) : Measurable (F e) := measurable_openGapBondFactor W g z p e
  have hf (e : Fin n) : Measurable (f e) := (hF e).comp
    ((continuous_assembleOpen W (openGapCells g)).measurable.comp (measurable_openGapRowEntryExtend W g e))
  have hEq (e : Fin n) (x : OpenDirectedEntry W (openGapCells g) → ℂ) :
      F e (assembleOpen x)=f e (fun j ↦ x (E e j)) := by
    let y := openGapRowEntryExtend g e (fun j ↦ x (E e j))
    have hA := openPathSupportedMatrix_shift _ (openPathSupportedMatrix_assembleOpen x) z
    have hB := openPathSupportedMatrix_shift _ (openPathSupportedMatrix_assembleOpen y) z
    apply congrArg (squareMassPower p)
    apply openForwardBlock_gapCompressed_eq_of_rows g _ _ hA hB e
    intro i j hij
    have hXY : assembleOpen x i j=assembleOpen y i j := by
      by_cases h : OpenAdjacent i.1 j.1
      · simp only [assembleOpen,dite_eq_left h,y,openGapRowEntryExtend,dite_eq_left hij]
        rfl
      · simp only [assembleOpen,dite_eq_right h]
    simp only [shiftedBandMatrix,Matrix.sub_apply,hXY]
  let G (A : BandMatrix W (openGapCells g)) := ∏ e, F e A
  have hG : Measurable G := Finset.measurable_fun_prod _ fun e _ ↦ hF e
  change (∫⁻ A, G A ∂μ.map assembleOpen) = ∏ e, ∫⁻ A, F e A ∂μ.map assembleOpen
  rw [lintegral_map hG (continuous_assembleOpen W (openGapCells g)).measurable]
  calc
    _ = ∫⁻ x, ∏ e, f e (fun j ↦ x (E e j)) ∂μ := by
      apply lintegral_congr
      intro x
      exact Finset.prod_congr rfl fun e _ ↦ hEq e x
    _ = ∏ e, ∫⁻ x, f e (fun j ↦ x (E e j)) ∂μ :=
      lintegral_pi_observable_prod_eq_marginals (entryLaw W) E (disjoint_openGapRowEntryEmbedding W g) f hf
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e _
      rw [lintegral_map (hF e) (continuous_assembleOpen W (openGapCells g)).measurable]
      exact lintegral_congr fun x ↦ (hEq e x).symm

end NHBandPoisson
