module

public import NHBandPoisson.GaussianUnitary
public import NHBandPoisson.Delocalization

/-! Blockwise unitary conjugation of the Gaussian ring ensemble. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev SupportedBlock (ℓ : ℕ) := {p : Fin ℓ × Fin ℓ // Adjacent p.1 p.2}

abbrev BlockEntries (W ℓ : ℕ) := SupportedBlock ℓ → Fin W × Fin W → ℂ

/-- Group directed samples by the block pair, with each block vectorized by columns. -/
def entryBlockEquiv (W ℓ : ℕ) :
    DirectedEntry W ℓ ≃ SupportedBlock ℓ × (Fin W × Fin W) where
  toFun p := (⟨(p.val.1.1, p.val.2.1), p.property⟩, (p.val.2.2, p.val.1.2))
  invFun p := ⟨((p.1.val.1, p.2.2), (p.1.val.2, p.2.1)), p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def entriesAsBlocks (W ℓ : ℕ) : (DirectedEntry W ℓ → ℂ) ≃ᵐ BlockEntries W ℓ where
  toFun x p ij := x ((entryBlockEquiv W ℓ).symm (p, ij))
  invFun y p := y ((entryBlockEquiv W ℓ) p).1 ((entryBlockEquiv W ℓ) p).2
  left_inv x := funext fun p ↦ congrArg x ((entryBlockEquiv W ℓ).symm_apply_apply p)
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun p ↦ Measurable.of_eval fun ij ↦
    measurable_pi_apply ((entryBlockEquiv W ℓ).symm (p, ij))
  measurable_invFun := Measurable.of_eval fun p ↦
    (measurable_pi_apply ((entryBlockEquiv W ℓ) p).2).comp
      (measurable_pi_apply ((entryBlockEquiv W ℓ) p).1)

@[simp] theorem entriesAsBlocks_apply (x : DirectedEntry W ℓ → ℂ)
    (p : SupportedBlock ℓ) (ij : Fin W × Fin W) :
    entriesAsBlocks W ℓ x p ij = x ((entryBlockEquiv W ℓ).symm (p, ij)) := rfl

@[simp] theorem entriesAsBlocks_symm_apply (x : BlockEntries W ℓ) (p : DirectedEntry W ℓ) :
    (entriesAsBlocks W ℓ).symm x p = x ((entryBlockEquiv W ℓ) p).1 ((entryBlockEquiv W ℓ) p).2 := rfl

noncomputable def blocksLaw (W ℓ : ℕ) : Measure (BlockEntries W ℓ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ entryLaw W

instance (W ℓ : ℕ) : IsProbabilityMeasure (blocksLaw W ℓ) := by
  unfold blocksLaw
  infer_instance

theorem sampleLaw_map_entriesAsBlocks (W ℓ : ℕ) :
    (sampleLaw W ℓ).map (entriesAsBlocks W ℓ) = blocksLaw W ℓ := by
  let e := entriesAsBlocks W ℓ
  let E := entryBlockEquiv W ℓ
  let ν := blocksLaw W ℓ
  have he : ν.map e.symm = sampleLaw W ℓ := by
    symm
    unfold sampleLaw
    apply Measure.pi_eq
    intro U hU
    have hs : e.symm ⁻¹' Set.univ.pi U =
        Set.univ.pi (fun (p : SupportedBlock ℓ) ↦ Set.univ.pi (fun ij ↦ U (E.symm (p, ij)))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, e, entriesAsBlocks_symm_apply]
      constructor
      · intro h p ij
        have hh := h (E.symm (p, ij))
        simpa only [← show E = entryBlockEquiv W ℓ from rfl, Equiv.apply_symm_apply] using hh
      · intro h p
        have hh := h (E p).1 (E p).2
        change x (E p).1 (E p).2 ∈ U (E.symm (E p)) at hh
        rw [Equiv.symm_apply_apply] at hh
        exact hh
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hU), hs]
    unfold ν blocksLaw
    simp only [Measure.pi_pi]
    let f (p : SupportedBlock ℓ × (Fin W × Fin W)) := entryLaw W (U (E.symm p))
    calc
      _ = ∏ p, f p := (Fintype.prod_prod_type f).symm
      _ = _ := E.symm.prod_comp (fun p ↦ entryLaw W (U p))
  change (sampleLaw W ℓ).map e = ν
  rw [← he, Measure.map_map e.measurable e.symm.measurable]
  have hid : (e : _ → _) ∘ e.symm = id := funext e.apply_symm_apply
  rw [hid, Measure.map_id]

noncomputable def assembleBlocks (x : BlockEntries W ℓ) : BandMatrix W ℓ :=
  assemble ((entriesAsBlocks W ℓ).symm x)

theorem measurable_assembleBlocks (W ℓ : ℕ) :
    Measurable (assembleBlocks (W := W) (ℓ := ℓ)) :=
  (continuous_assemble W ℓ).measurable.comp (entriesAsBlocks W ℓ).symm.measurable

theorem matrixLaw_eq_map_blocks (W ℓ : ℕ) :
    matrixLaw W ℓ = (blocksLaw W ℓ).map assembleBlocks := by
  rw [← sampleLaw_map_entriesAsBlocks, Measure.map_map (measurable_assembleBlocks W ℓ)
    (entriesAsBlocks W ℓ).measurable]
  have h : assembleBlocks ∘ entriesAsBlocks W ℓ = assemble := by
    funext x
    rw [Function.comp_apply, assembleBlocks, MeasurableEquiv.symm_apply_apply]
  rw [h, matrixLaw]

/-- Apply a separate row and column unitary change of basis to each stored block. -/
noncomputable def transformBlocks (U V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (x : BlockEntries W ℓ) : BlockEntries W ℓ :=
  fun p ↦ (U p.val.1 * Matrix.of (fun i j ↦ x p (j, i)) * (V p.val.2)ᴴ).vec

theorem blocksLaw_map_transformBlocks (U V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) (hV : ∀ b, V b * (V b)ᴴ = 1) :
    (blocksLaw W ℓ).map (transformBlocks U V) = blocksLaw W ℓ := by
  let T (p : SupportedBlock ℓ) (x : Fin W × Fin W → ℂ) :=
    (U p.val.1 * Matrix.of (fun i j ↦ x (j, i)) * (V p.val.2)ᴴ).vec
  have hT (p : SupportedBlock ℓ) : Measurable (T p) := by
    have hM : Continuous (fun x : Fin W × Fin W → ℂ ↦ Matrix.of (fun i j ↦ x (j, i))) :=
      continuous_matrix fun i j ↦ continuous_apply (j, i)
    have hVec : Continuous (Matrix.vec : Matrix (Fin W) (Fin W) ℂ → Fin W × Fin W → ℂ) :=
      continuous_pi fun q ↦ (continuous_apply q.1).comp (continuous_apply q.2)
    exact (hVec.comp (((continuous_const.mul hM).mul continuous_const))).measurable
  unfold blocksLaw
  change (Measure.pi (fun _ : SupportedBlock ℓ ↦ Measure.pi (fun _ : Fin W × Fin W ↦ entryLaw W))).map
      (fun x p ↦ T p (x p)) = _
  rw [Measure.pi_map_pi (fun p ↦ (hT p).aemeasurable)]
  congr 1
  funext p
  simp only [entryLaw_eq_circularGaussian]
  exact map_circularGaussian_pi_block _ _ _ (hU p.val.1) (hV p.val.2)

noncomputable def conjugateBlocks (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) :
    BlockEntries W ℓ → BlockEntries W ℓ := transformBlocks U U

theorem blocksLaw_map_conjugateBlocks (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) :
    (blocksLaw W ℓ).map (conjugateBlocks U) = blocksLaw W ℓ :=
  blocksLaw_map_transformBlocks U U hU hU

/-- Form the block diagonal change of basis matrix on all sites. -/
def diagonalBlockMatrix (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) : BandMatrix W ℓ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then U i.1 i.2 j.2 else 0

/-- Read one block, whether or not it is supported by the band. -/
def extractBlock (A : BandMatrix W ℓ) (b c : Fin ℓ) : Matrix (Fin W) (Fin W) ℂ :=
  Matrix.of fun r s ↦ A (b, r) (c, s)

theorem extractBlock_diagonalBlockMatrix_mul (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (A : BandMatrix W ℓ) (b c : Fin ℓ) :
    extractBlock (diagonalBlockMatrix U * A) b c = U b * extractBlock A b c := by
  ext r s
  simp only [extractBlock, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  have h (k : Fin ℓ) :
      (∑ t : Fin W, diagonalBlockMatrix U (b, r) (k, t) * A (k, t) (c, s)) =
        if b = k then ∑ t : Fin W, U b r t * A (k, t) (c, s) else 0 := by
    by_cases hbk : b = k <;> simp [diagonalBlockMatrix, hbk]
  simp_rw [h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem extractBlock_mul_diagonalBlockMatrix (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (A : BandMatrix W ℓ) (b c : Fin ℓ) :
    extractBlock (A * diagonalBlockMatrix U) b c = extractBlock A b c * U c := by
  ext r s
  simp only [extractBlock, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  have h (k : Fin ℓ) :
      (∑ t : Fin W, A (b, r) (k, t) * diagonalBlockMatrix U (k, t) (c, s)) =
        if k = c then ∑ t : Fin W, A (b, r) (k, t) * U c t s else 0 := by
    by_cases hkc : k = c <;> simp [diagonalBlockMatrix, hkc]
  simp_rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem diagonalBlockMatrix_conjTranspose (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) :
    (diagonalBlockMatrix U)ᴴ = diagonalBlockMatrix (fun k ↦ (U k)ᴴ) := by
  ext i j
  by_cases h : i.1 = j.1
  · simp [diagonalBlockMatrix, Matrix.conjTranspose_apply, h]
  · simp [diagonalBlockMatrix, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem extractBlock_assembleBlocks (x : BlockEntries W ℓ) (b c : Fin ℓ) :
    extractBlock (assembleBlocks x) b c =
      if h : Adjacent b c then Matrix.of (fun r s ↦ x ⟨(b, c), h⟩ (s, r)) else 0 := by
  ext r s
  simp only [extractBlock, Matrix.of_apply, assembleBlocks, assemble, entriesAsBlocks_symm_apply]
  by_cases h : Adjacent b c <;> simp [h, entryBlockEquiv]

theorem assembleBlocks_transformBlocks (U V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (x : BlockEntries W ℓ) :
    assembleBlocks (transformBlocks U V x) =
      diagonalBlockMatrix U * assembleBlocks x * (diagonalBlockMatrix V)ᴴ := by
  ext i j
  let b := i.1
  let c := j.1
  have h : extractBlock (assembleBlocks (transformBlocks U V x)) b c =
      extractBlock (diagonalBlockMatrix U * assembleBlocks x * (diagonalBlockMatrix V)ᴴ) b c := by
    rw [diagonalBlockMatrix_conjTranspose, extractBlock_mul_diagonalBlockMatrix,
      extractBlock_diagonalBlockMatrix_mul, extractBlock_assembleBlocks, extractBlock_assembleBlocks]
    by_cases hbc : Adjacent b c
    · simp only [dite_eq_left hbc, transformBlocks]
      ext r s
      rfl
    · simp [hbc]
  exact congrArg (fun A : Matrix (Fin W) (Fin W) ℂ ↦ A i.2 j.2) h

theorem measurable_transformBlocks (U V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) :
    Measurable (transformBlocks U V) := by
  refine Measurable.of_eval fun p ↦ ?_
  have hm : Continuous (fun x : BlockEntries W ℓ ↦ Matrix.of (fun i j ↦ x p (j, i))) :=
    continuous_matrix fun i j ↦ (continuous_apply (j, i)).comp (continuous_apply p)
  have hV : Continuous (Matrix.vec : Matrix (Fin W) (Fin W) ℂ → Fin W × Fin W → ℂ) :=
    continuous_pi fun q ↦ (continuous_apply q.1).comp (continuous_apply q.2)
  exact (hV.comp ((continuous_const.mul hm).mul continuous_const)).measurable

/-- The Gaussian band law is invariant under separate blockwise unitary changes to its rows and columns. -/
theorem matrixLaw_map_diagonalBlock_transform (U V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) (hV : ∀ b, V b * (V b)ᴴ = 1) :
    (matrixLaw W ℓ).map (fun A ↦ diagonalBlockMatrix U * A * (diagonalBlockMatrix V)ᴴ) =
      matrixLaw W ℓ := by
  have hC : Measurable (fun A : BandMatrix W ℓ ↦
      diagonalBlockMatrix U * A * (diagonalBlockMatrix V)ᴴ) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have h : (fun A ↦ diagonalBlockMatrix U * A * (diagonalBlockMatrix V)ᴴ) ∘ assembleBlocks =
      assembleBlocks ∘ transformBlocks U V :=
    funext fun x ↦ (assembleBlocks_transformBlocks U V x).symm
  rw [matrixLaw_eq_map_blocks, Measure.map_map hC (measurable_assembleBlocks W ℓ), h,
    ← Measure.map_map (measurable_assembleBlocks W ℓ) (measurable_transformBlocks U V),
    blocksLaw_map_transformBlocks U V hU hV]

theorem assembleBlocks_conjugateBlocks (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (x : BlockEntries W ℓ) :
    assembleBlocks (conjugateBlocks U x) =
      diagonalBlockMatrix U * assembleBlocks x * (diagonalBlockMatrix U)ᴴ :=
  assembleBlocks_transformBlocks U U x

theorem measurable_conjugateBlocks (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) :
    Measurable (conjugateBlocks U) :=
  measurable_transformBlocks U U

theorem matrixLaw_map_diagonalBlock_conjugation (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) :
    (matrixLaw W ℓ).map (fun A ↦ diagonalBlockMatrix U * A * (diagonalBlockMatrix U)ᴴ) =
      matrixLaw W ℓ :=
  matrixLaw_map_diagonalBlock_transform U U hU hU

theorem diagonalBlockMatrix_mul_diagonalBlockMatrix (U V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) :
    diagonalBlockMatrix U * diagonalBlockMatrix V =
      diagonalBlockMatrix (fun b ↦ U b * V b) := by
  ext i j
  have he (B : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (b c : Fin ℓ) :
      extractBlock (diagonalBlockMatrix B) b c = if b = c then B b else 0 := by
    ext r s
    by_cases h : b = c <;> simp [extractBlock, diagonalBlockMatrix, h]
  have hh : extractBlock (diagonalBlockMatrix U * diagonalBlockMatrix V) i.1 j.1 =
      extractBlock (diagonalBlockMatrix (fun b ↦ U b * V b)) i.1 j.1 := by
    rw [extractBlock_diagonalBlockMatrix_mul, he, he]
    by_cases h : i.1 = j.1 <;> simp [h]
  exact congrArg (fun B : Matrix (Fin W) (Fin W) ℂ ↦ B i.2 j.2) hh

theorem diagonalBlockMatrix_one :
    diagonalBlockMatrix (fun _ : Fin ℓ ↦ (1 : Matrix (Fin W) (Fin W) ℂ)) =
      (1 : BandMatrix W ℓ) := by
  ext i j
  simp only [diagonalBlockMatrix, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : i.1 = j.1 <;> simp [h]

theorem diagonalBlockMatrix_mul_conjTranspose (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) :
    diagonalBlockMatrix U * (diagonalBlockMatrix U)ᴴ = 1 := by
  rw [diagonalBlockMatrix_conjTranspose, diagonalBlockMatrix_mul_diagonalBlockMatrix,
    show (fun b ↦ U b * (U b)ᴴ) = (fun _ ↦ 1) from funext hU, diagonalBlockMatrix_one]

theorem diagonalBlockMatrix_conjTranspose_mul (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, (U b)ᴴ * U b = 1) :
    (diagonalBlockMatrix U)ᴴ * diagonalBlockMatrix U = 1 := by
  rw [diagonalBlockMatrix_conjTranspose, diagonalBlockMatrix_mul_diagonalBlockMatrix,
    show (fun b ↦ (U b)ᴴ * U b) = (fun _ ↦ 1) from funext hU, diagonalBlockMatrix_one]

theorem diagonalBlockMatrix_mulVec_block (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (v : BandVector W ℓ) (b : Fin ℓ) (a : Fin W) :
    (diagonalBlockMatrix U *ᵥ v) (b, a) = (U b *ᵥ (fun j ↦ v (b, j))) a := by
  change (∑ i : Site W ℓ, diagonalBlockMatrix U (b, a) i * v i) = ∑ t, U b a t * v (b, t)
  rw [Fintype.sum_prod_type]
  have h (k : Fin ℓ) :
      (∑ t : Fin W, diagonalBlockMatrix U (b, a) (k, t) * v (k, t)) =
        if b = k then ∑ t : Fin W, U b a t * v (k, t) else 0 := by
    by_cases hbk : b = k <;> simp [diagonalBlockMatrix, hbk]
  simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Each block mass is invariant under the change of basis. -/
theorem blockMass_diagonalBlockMatrix_mulVec (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, (U b)ᴴ * U b = 1) (v : BandVector W ℓ) (b : Fin ℓ) :
    blockMass (diagonalBlockMatrix U *ᵥ v) b = blockMass v b := by
  simp only [blockMass, diagonalBlockMatrix_mulVec_block]
  exact sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one (U b) (hU b) (fun i ↦ v (b, i))

theorem totalMass_diagonalBlockMatrix_mulVec (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, (U b)ᴴ * U b = 1) (v : BandVector W ℓ) :
    totalMass (diagonalBlockMatrix U *ᵥ v) = totalMass v := by
  simp only [totalMass, blockMass_diagonalBlockMatrix_mulVec U hU]

end NHBandPoisson
