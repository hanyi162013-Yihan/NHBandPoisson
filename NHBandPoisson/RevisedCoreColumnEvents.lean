module

public import NHBandPoisson.RevisedCoreColumnFrame

/-! Homogeneous tests of the actual end-source column. The denominator
is the mass on its source window, including the one neighboring block. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "C" => Fin (m+1)

def revisedCoreInverseWindow (i : Site W n) (k : Fin n) (T : BandMatrix W n) :=
  revisedCoreWindow k (T⁻¹.col i)

theorem measurable_revisedCoreInverseWindow (i : Site W n) (k : Fin n) :
    Measurable (revisedCoreInverseWindow i k) :=
  (continuous_poissonColumn (fun x : RevisedCoreIndex W k ↦ x.val) i).measurable.comp
    measurable_complexMatrixInverse

def revisedCoreEndEvent (i : Site W n) (k : Fin n) (t : ℝ) :=
  {T : BandMatrix W n |
    t * ‖revisedCoreInverseWindow i i.1 T‖^2 < ‖revisedCoreInverseWindow i k T‖^2}

theorem measurable_revisedCoreEndEvent (i : Site W n) (k : Fin n) (t : ℝ) :
    MeasurableSet (revisedCoreEndEvent i k t) :=
  measurableSet_lt (measurable_const.mul
    ((measurable_revisedCoreInverseWindow i i.1).norm.pow_const 2))
    ((measurable_revisedCoreInverseWindow i k).norm.pow_const 2)

def revisedCoreRead (H : Matrix (Site W n) C ℂ) (k : Fin n) :=
  H.submatrix (directionRestrict E k) id

theorem revisedCoreEnergy_bound {w : ℂ} (hw : ‖w‖^2 ≤ 1) (v : DirectionWindow W a) :
    directionEnergy w v ≤ 3 := by
  let e : Fin W ↪ RevisedCoreIndex W a :=
    ⟨directionCenter a,fun _ _ h ↦ congrArg (fun u : RevisedCoreIndex W a ↦ u.val.2) h⟩
  have hs : (∑ j : Fin W, ‖v (directionCenter a j)‖^2) ≤ ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun i : RevisedCoreIndex W a ↦ ‖v i‖^2)
      (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_map] at h
    exact h
  by_cases hv : v = 0
  · simp [hv,directionEnergy]
  rw [directionEnergy,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))]
  exact mul_le_mul (by linarith) hs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)

theorem revisedCore_spectrum_bound {w : ℂ} (hw : ‖w‖^2 ≤ 1) (b : C → ℝ)
    (V : Matrix (RevisedCoreIndex W a) C ℂ)
    (h : ∀ v, directionAverage b v ≤ directionEnergy w (WithLp.toLp 2 (V *ᵥ v))) (j : C) :
    b j ≤ 3 := by
  have he : directionAverage b (Pi.single j 1) = b j := by
    simp [directionAverage,directionTotal,Pi.single_apply,apply_ite,ite_pow]
  exact he.symm.trans_le ((h _).trans (revisedCoreEnergy_bound hw _))

theorem revisedCore_frame_mass {I : Type*} [Fintype I]
    (V : Matrix I C ℂ) (hv : Vᴴ*V = 1) :
    matrixSquareMass V = m+1 := by
  have hh : ∀ j : C, ∑ i, ‖V i j‖^2 = 1 := by
    intro j
    have he := directionTotal_frame V hv (Pi.single j 1)
    simpa [Matrix.mulVec_single_one,directionTotal,Pi.single_apply,apply_ite,ite_pow,Matrix.col] using he
  simp [matrixSquareMass,hh]

theorem revisedCore_read_window (T : BandMatrix W n) (i : Site W n) (k : Fin n)
    (H : Matrix (Site W n) C ℂ) (v : C → ℂ) (z : ℂ)
    (h : T⁻¹.col i = z • (H *ᵥ v)) :
    revisedCoreInverseWindow i k T = z • WithLp.toLp 2 (revisedCoreRead H k *ᵥ v) := by
  rw [revisedCoreInverseWindow,h]
  rfl

theorem revisedCore_read_event (T : BandMatrix W n) (i : Site W n) (k : Fin n) (t : ℝ)
    (H : Matrix (Site W n) C ℂ) (v : C → ℂ) (z : ℂ) (hz : z ≠ 0)
    (h : T⁻¹.col i = z • (H *ᵥ v)) :
    T ∈ revisedCoreEndEvent i k t ↔
      v ∈ revisedCoreRatioTest (revisedCoreRead H k) (revisedCoreRead H i.1) t := by
  simp only [revisedCoreEndEvent,Set.mem_ofPred_eq,revisedCore_read_window T i _ H v z h,
    norm_smul,mul_pow]
  rw [mul_left_comm,mul_lt_mul_iff_right₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  simp only [EuclideanSpace.norm_sq_eq]
  rfl

theorem DirectionRows.revisedCore_column (R : DirectionRows i a p)
    (T : BandMatrix W n) (w : ℂ) (H : Matrix (Site W n) C ℂ)
    (hv : (revisedCoreRead H a)ᴴ * revisedCoreRead H a = 1)
    (hspan : ∀ Y, (directionRefresh a (T,Y)).det ≠ 0 →
      ∃ v, (directionRefresh a (T,Y))⁻¹.col i = H *ᵥ v)
    (hw : 0 < W)
    (hdet : ∀ᵐ Y ∂openMatrixLaw W n, (directionRefresh a (T,shiftedBandMatrix Y w)).det ≠ 0) :
    ∀ᵐ Y ∂openMatrixLaw W n, ∃ z : ℂ, z ≠ 0 ∧
      (directionRefresh a (T,shiftedBandMatrix Y w))⁻¹.col i =
      z • (H *ᵥ directionNull (R.noise E (revisedCoreRead H a) Y + R.shift w (revisedCoreRead H a))) := by
  let V := revisedCoreRead H a
  let Z := R.noise E V
  let M := R.shift w V
  have hZ := DirectionRows.noise_law R.entry_open hw V hv
  filter_upwards [hdet,ae_openMatrixLaw_supported W n,hZ.quasiMeasurePreserving.ae
    (ae_directionMinor M)] with Y hy hs hm
  obtain ⟨v,hv⟩ := hspan _ hy
  obtain ⟨hne,hker⟩ := R.revisedCore_kernel T Y w ((directionSupported_open hs a).shift w) H v hy hv
  have he := directionNull_unique (Z Y + M) hm v hker
  have hp : v p ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact hne he
  refine ⟨v p,hp,hv.trans ?_⟩
  rw [← Matrix.mulVec_smul]
  exact congrArg H.mulVec he

end NHBandPoisson
