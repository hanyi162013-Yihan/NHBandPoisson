module

public import NHBandPoisson.PeriodicUniformMaximizerWeights
public import Mathlib.Probability.UniformOn

/-! A uniformly chosen maximizing block is exactly uniform on the
finite ring and independent of rotation-invariant observations. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Classical Matrix

namespace NHBandPoisson

variable {W L : ℕ}

def rotateRingBlocks [NeZero L] (a : Fin L) (A : BandMatrix W L) : BandMatrix W L :=
  A.submatrix (ringBlockRotation W a) (ringBlockRotation W a)

theorem measurePreserving_rotateRingBlocks [NeZero L] (a : Fin L) :
    MeasurePreserving (rotateRingBlocks (W := W) a) (matrixLaw W L) (matrixLaw W L) :=
  ⟨(continuous_id.matrix_submatrix _ _).measurable, matrixLaw_map_blockRotation W a⟩

def orientedLineMaximizerWeight (left : Bool) (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) (b : Fin L) : ℝ≥0∞ :=
  orderedLineMaximizerWeight (if left then Aᴴ else A) j b

theorem measurable_orientedLineMaximizerWeight (left : Bool) (j : Fin (Fintype.card (Site W L))) (b : Fin L) :
    Measurable (fun A : BandMatrix W L ↦ orientedLineMaximizerWeight left A j b) := by
  cases left
  · exact measurable_orderedLineMaximizerWeight j b
  · exact (measurable_orderedLineMaximizerWeight j b).comp (continuous_adjoint W L).measurable

theorem sum_orientedLineMaximizerWeight (hL : 0 < L) (left : Bool) (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) :
    ∑ b, orientedLineMaximizerWeight left A j b = 1 :=
  sum_blockMaximizerWeight hL _

theorem orientedLineMaximizerWeight_rotate [NeZero L] (left : Bool) (a b : Fin L) (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) :
    orientedLineMaximizerWeight left (rotateRingBlocks a A) j b =
      orientedLineMaximizerWeight left A j (b + a) := by
  cases left
  · exact orderedLineMaximizerWeight_blockRotation A j a b
  · change orderedLineMaximizerWeight (rotateRingBlocks a A)ᴴ j b =
        orderedLineMaximizerWeight Aᴴ j (b + a)
    rw [rotateRingBlocks, Matrix.conjTranspose_submatrix, orderedLineMaximizerWeight_blockRotation]

theorem lintegral_mul_orientedLineMaximizerWeight_eq_uniform [NeZero L] (left : Bool)
    (j : Fin (Fintype.card (Site W L))) (g : BandMatrix W L → ℝ≥0∞) (hg : Measurable g)
    (hInv : ∀ a A, g (rotateRingBlocks a A) = g A) (b : Fin L) :
    (∫⁻ A, g A * orientedLineMaximizerWeight left A j b ∂matrixLaw W L) =
      (∫⁻ A, g A ∂matrixLaw W L) / (L : ℝ≥0∞) := by
  let μ := matrixLaw W L
  let M (d : Fin L) := ∫⁻ A, g A * orientedLineMaximizerWeight left A j d ∂μ
  have hRot (a d : Fin L) : M d = M (d + a) := by
    have h := (measurePreserving_rotateRingBlocks (W := W) a).lintegral_comp
      (hg.mul (measurable_orientedLineMaximizerWeight left j d))
    change (∫⁻ A, g (rotateRingBlocks a A) * orientedLineMaximizerWeight left (rotateRingBlocks a A) j d ∂μ) =
      M d at h
    simp_rw [hInv, orientedLineMaximizerWeight_rotate] at h
    exact h.symm
  have hEq (d : Fin L) : M d = M b := by
    simpa only [add_sub_cancel] using hRot (b - d) d
  have hSum : (∑ d, M d) = ∫⁻ A, g A ∂μ := by
    change (∑ d : Fin L, ∫⁻ A, g A * orientedLineMaximizerWeight left A j d ∂μ) = _
    rw [← lintegral_finsetSum (f := fun d A ↦ g A * orientedLineMaximizerWeight left A j d)
      _ (fun d _ ↦ hg.mul (measurable_orientedLineMaximizerWeight left j d))]
    simp_rw [← Finset.mul_sum, sum_orientedLineMaximizerWeight (NeZero.pos L), mul_one]
  have hConst : (L : ℝ≥0∞) * M b = ∫⁻ A, g A ∂μ := by
    simpa only [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hSum
  change M b = _
  rw [ENNReal.div_eq_inv_mul, ← hConst, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne L) (ENNReal.natCast_ne_top L), one_mul]

def orientedLineAnchorLaw (left : Bool) (j : Fin (Fintype.card (Site W L))) :
    Measure (BandMatrix W L × Fin L) :=
  ∑ b, ((matrixLaw W L).withDensity (fun A ↦ orientedLineMaximizerWeight left A j b)).map
    (fun A ↦ (A, b))

theorem orientedLineAnchorLaw_prod_apply (left : Bool) (j : Fin (Fintype.card (Site W L)))
    {A : Set (BandMatrix W L)} (hA : MeasurableSet A) (C : Set (Fin L)) :
    orientedLineAnchorLaw left j (A ×ˢ C) =
      ∑ b, if b ∈ C then ∫⁻ M in A, orientedLineMaximizerWeight left M j b ∂matrixLaw W L else 0 := by
  rw [orientedLineAnchorLaw, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro b _
  have hC : MeasurableSet C := C.to_countable.measurableSet
  have hMap : Measurable (fun M : BandMatrix W L ↦ (M, b)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hMap (hA.prod hC)]
  by_cases hb : b ∈ C
  · rw [ite_eq_left hb, show (fun M : BandMatrix W L ↦ (M, b)) ⁻¹' (A ×ˢ C) = A by ext M; simp [hb],
      withDensity_apply _ hA]
  · rw [ite_eq_right hb, show (fun M : BandMatrix W L ↦ (M, b)) ⁻¹' (A ×ˢ C) = ∅ by ext M; simp [hb],
      measure_empty]

theorem map_fst_orientedLineAnchorLaw (hL : 0 < L) (left : Bool)
    (j : Fin (Fintype.card (Site W L))) :
    (orientedLineAnchorLaw left j).map Prod.fst = matrixLaw W L := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, show Prod.fst ⁻¹' A = A ×ˢ (univ : Set (Fin L)) by ext p; simp,
    orientedLineAnchorLaw_prod_apply left j hA]
  simp only [mem_univ, ite_true]
  rw [← lintegral_finsetSum _ (fun b _ ↦ measurable_orientedLineMaximizerWeight left j b)]
  simp_rw [sum_orientedLineMaximizerWeight hL]
  exact setLIntegral_one A

theorem isProbabilityMeasure_orientedLineAnchorLaw (hL : 0 < L) (left : Bool)
    (j : Fin (Fintype.card (Site W L))) : IsProbabilityMeasure (orientedLineAnchorLaw left j) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    (map_fst_orientedLineAnchorLaw hL left j ▸ inferInstance)

theorem map_orientedLineAnchorLaw_eq_product [NeZero L] (left : Bool)
    (j : Fin (Fintype.card (Site W L))) {X : Type*} [MeasurableSpace X]
    (F : BandMatrix W L → X) (hF : Measurable F) (hInv : ∀ a A, F (rotateRingBlocks a A) = F A) :
    (orientedLineAnchorLaw left j).map (fun p ↦ (F p.1, p.2)) =
      ((matrixLaw W L).map F).prod (uniformOn (univ : Set (Fin L))) := by
  have : IsProbabilityMeasure (orientedLineAnchorLaw left j) :=
    isProbabilityMeasure_orientedLineAnchorLaw (NeZero.pos L) left j
  have : Nonempty (Fin L) := ⟨⟨0, NeZero.pos L⟩⟩
  let G (p : BandMatrix W L × Fin L) := (F p.1, p.2)
  have hG : Measurable G := (hF.comp measurable_fst).prodMk measurable_snd
  apply Measure.ext_prod
  intro U C hU hC
  let V := F ⁻¹' U
  have hV : MeasurableSet V := hF hU
  let μ := matrixLaw W L
  have he : G ⁻¹' (U ×ˢ C) = V ×ˢ C := rfl
  rw [Measure.map_apply hG (hU.prod hC), he, orientedLineAnchorLaw_prod_apply left j hV,
    Measure.prod_prod, Measure.map_apply hF hU, uniformOn_univ, Fintype.card_fin]
  let g := V.indicator (fun _ : BandMatrix W L ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hV
  have hGInv (a : Fin L) (A : BandMatrix W L) : g (rotateRingBlocks a A) = g A := by
    have h : rotateRingBlocks a A ∈ V ↔ A ∈ V := by change F (rotateRingBlocks a A) ∈ U ↔ F A ∈ U; rw [hInv]
    by_cases ha : A ∈ V
    · simp [g, ha, h.mpr ha]
    · simp [g, ha, mt h.mp ha]
  have hInt (b : Fin L) : (∫⁻ A in V, orientedLineMaximizerWeight left A j b ∂μ) = μ V / (L : ℝ≥0∞) := by
    have h := lintegral_mul_orientedLineMaximizerWeight_eq_uniform left j g hg hGInv b
    have he : (fun A ↦ g A * orientedLineMaximizerWeight left A j b) =
        V.indicator (fun A ↦ orientedLineMaximizerWeight left A j b) := by
      funext A
      by_cases ha : A ∈ V <;> simp [g, ha]
    rw [he, lintegral_indicator hV, show (∫⁻ A, g A ∂μ) = μ V by
      rw [show g = _ from rfl, lintegral_indicator hV]; exact setLIntegral_one V] at h
    exact h
  change (∑ b : Fin L, if b ∈ C then ∫⁻ A in V, orientedLineMaximizerWeight left A j b ∂μ else 0) =
    μ V * (Measure.count C / (L : ℝ≥0∞))
  simp_rw [hInt]
  have hCount : Measure.count C = ((Finset.univ.filter (fun b ↦ b ∈ C)).card : ℝ≥0∞) := by
    have hf : ((Finset.univ.filter (fun b ↦ b ∈ C) : Finset (Fin L)) : Set (Fin L)) = C := by ext b; simp
    exact (congrArg Measure.count hf).symm.trans (Measure.count_apply_finset _)
  rw [hCount, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change _ = μ V * _
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ac_rfl

end NHBandPoisson
