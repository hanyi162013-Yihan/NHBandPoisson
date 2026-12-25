module

public import NHBandPoisson.PoissonNearCut
public import NHBandPoisson.BoxResolventMoments

/-! Section 6.2. The two center columns are evaluated on exactly the
coordinates used in the residue comparison. Both have a uniform moment
of order 3/2 under the same ring law, with no loss from the embedding. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W L n : ℕ}

/-- The three-block norm of the column at source i, around block b.
The embedding allows evaluation on the ring and on the leaf using
the same target coordinates. -/
def revisedCoreNorm (e : Site W n ↪ Site W L) (i : Site W n)
    (b : Fin n) (w : ℂ) (X : BandMatrix W L) : ℝ :=
  ‖poissonColumn (fun a : AdjacentRowColumns OpenAdjacent (b,i.2) ↦ e a.val)
    (e i) (shiftedBandMatrix X w)⁻¹‖ / Real.sqrt W

theorem revisedCoreNorm_nonneg (e : Site W n ↪ Site W L) (i : Site W n)
    (b : Fin n) (w : ℂ) (X : BandMatrix W L) :
    0 ≤ revisedCoreNorm e i b w X :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem measurable_revisedCoreNorm (e : Site W n ↪ Site W L) (i : Site W n)
    (b : Fin n) (w : ℂ) : Measurable (revisedCoreNorm e i b w) :=
  (((continuous_poissonColumn _ _).measurable.comp
    (measurable_shiftedBandMatrix_inverse_joint.comp
      (measurable_id.prodMk measurable_const))).norm).div_const _

def revisedCoreSites (e : Site W n ↪ Site W L) (i : Site W n) : Finset (Site W L) :=
  Finset.univ.map ((Function.Embedding.subtype (fun j : Site W n ↦ OpenAdjacent i.1 j.1)).trans e)

theorem revisedCoreNorm_sq (e : Site W n ↪ Site W L) (i : Site W n)
    (b : Fin n) (w : ℂ) (X : BandMatrix W L) :
    (revisedCoreNorm e i b w X)^2 =
      restrictedMass (revisedCoreSites e (b,i.2)) ((shiftedBandMatrix X w)⁻¹.col (e i)) / W := by
  rw [revisedCoreNorm,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),EuclideanSpace.norm_sq_eq,
    restrictedMass,revisedCoreSites,Finset.sum_map]
  rfl

/-- The numerical constant in the center bound, independent of all dimensions. -/
def revisedCoreMoment := 5 * (3 : ℝ) ^ (3/4 : ℝ)

theorem revisedCoreMoment_pos : 0 < revisedCoreMoment := by
  unfold revisedCoreMoment
  positivity

theorem revisedCoreNorm_moment (hW : 0 < W) (e : Site W n ↪ Site W L)
    (i : Site W n) (w : ℂ) (μ : Measure (BandMatrix W L))
    (h : (∫⁻ X, ENNReal.ofReal
      ((restrictedMass (revisedCoreSites e i) ((shiftedBandMatrix X w)⁻¹.col (e i))) ^
        (3/4 : ℝ)) ∂μ) ≤
      ENNReal.ofReal ((1 + (1 - (3/4 : ℝ))⁻¹) * (3 * (W : ℝ)) ^ (3/4 : ℝ))) :
    (∫⁻ X, ENNReal.ofReal ((revisedCoreNorm e i i.1 w X) ^ (3/2 : ℝ)) ∂μ) ≤
      ENNReal.ofReal revisedCoreMoment := by
  let c := ((W:ℝ)^(3/4 : ℝ))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have he (X : BandMatrix W L) :
      ENNReal.ofReal ((revisedCoreNorm e i i.1 w X) ^ (3/2 : ℝ)) =
        ENNReal.ofReal c * ENNReal.ofReal
          ((restrictedMass (revisedCoreSites e i) ((shiftedBandMatrix X w)⁻¹.col (e i))) ^
          (3/4 : ℝ)) := by
    rw [show (3/2:ℝ) = (2:ℕ) * (3/4:ℝ) by norm_num,
      Real.rpow_natCast_mul (revisedCoreNorm_nonneg _ _ _ _ _),revisedCoreNorm_sq,
      Real.div_rpow (restrictedMass_nonneg _ _) (Nat.cast_nonneg _),
      div_eq_inv_mul,ENNReal.ofReal_mul hc]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left h zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg _)]
  congr 1
  unfold c revisedCoreMoment
  rw [show (1 + (1 - (3/4:ℝ))⁻¹) = 5 by norm_num]
  have hp : 0 < (W:ℝ)^(3/4 : ℝ) := by positivity
  field_simp

theorem revisedCoreNorm_ring_moment (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (w : ℂ) :
    (∫⁻ X, ENNReal.ofReal ((revisedCoreNorm (P.leafSiteEmbedding W j) i i.1 w X) ^
      (3/2 : ℝ)) ∂matrixLaw W L) ≤ ENNReal.ofReal revisedCoreMoment := by
  refine revisedCoreNorm_moment hW _ _ _ _
    (lintegral_ringResolventColumn_active_le hW _ _ _ ?_ (by norm_num) (by norm_num))
  intro y hy
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hy
  exact openAdjacent_adjacent ((openAdjacent_boxInterval_iff (P.leafStart j)
    (P.leafStart_add_leafLength_le j) i.1 a.val.1).mpr a.property)

theorem revisedCoreNorm_open_moment (hW : 0 < W) (i : Site W n) (w : ℂ) :
    (∫⁻ X, ENNReal.ofReal ((revisedCoreNorm (Function.Embedding.refl _) i i.1 w X) ^
      (3/2 : ℝ)) ∂openMatrixLaw W n) ≤ ENNReal.ofReal revisedCoreMoment := by
  refine revisedCoreNorm_moment hW _ _ _ _
    (lintegral_openResolventColumn_active_le hW _ _ _ ?_ (by norm_num) (by norm_num))
  intro y hy
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hy
  exact a.property

def revisedCoreLeaf (P : OpenPathPartition L) (j : P.Leaf) (X : BandMatrix W L) :=
  P.leafMatrix (cutPeriodicWrap X) j

theorem measurePreserving_revisedCoreLeaf (W : ℕ) (P : OpenPathPartition L) (j : P.Leaf) :
    MeasurePreserving (revisedCoreLeaf P j) (matrixLaw W L) (openMatrixLaw W (P.leafLength j)) :=
  (measurePreserving_eval (μ := fun j ↦ openMatrixLaw W (P.leafLength j)) j).comp
    (P.measurePreserving_ringLeafMatrix W)

theorem revisedCoreNorm_leaf_moment (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (w : ℂ) :
    (∫⁻ X, ENNReal.ofReal ((revisedCoreNorm (Function.Embedding.refl _) i i.1 w
      (revisedCoreLeaf P j X)) ^ (3/2 : ℝ)) ∂matrixLaw W L) ≤
      ENNReal.ofReal revisedCoreMoment := by
  let F (Q : BandMatrix W (P.leafLength j)) :=
    ENNReal.ofReal ((revisedCoreNorm (Function.Embedding.refl _) i i.1 w Q) ^ (3/2 : ℝ))
  have hF : Measurable F :=
    ((measurable_revisedCoreNorm (Function.Embedding.refl _) i i.1 w).pow_const _).ennreal_ofReal
  exact ((measurePreserving_revisedCoreLeaf W P j).lintegral_comp hF).trans_le
    (revisedCoreNorm_open_moment hW i w)

def revisedCoreDifference (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (w : ℂ) (X : BandMatrix W L) : ℝ :=
  ‖poissonOpenColumnDifference X (revisedCoreLeaf P j X) (P.leafSiteEmbedding W j) i w 1 0‖

theorem revisedCoreDifference_le (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (w : ℂ) (X : BandMatrix W L) :
    revisedCoreDifference P j i w X ≤
      revisedCoreNorm (P.leafSiteEmbedding W j) i i.1 w X +
      revisedCoreNorm (Function.Embedding.refl _) i i.1 w (revisedCoreLeaf P j X) := by
  unfold revisedCoreDifference poissonOpenColumnDifference poissonResolventDifference revisedCoreNorm
  rw [zero_div,add_zero,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),← add_div,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

theorem poissonLeafColumn_eq_revisedCoreDifference (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (z : ℂ) (t : ℝ) (X : BandMatrix W L) (u : ℂ) :
    P.poissonLeafColumn j i z t X u =
      ENNReal.ofReal (revisedCoreDifference P j i (z + u/t) X) := by
  unfold OpenPathPartition.poissonLeafColumn revisedCoreDifference
    poissonOpenColumnDifference poissonResolventDifference
  rw [zero_div,add_zero]
  rfl

end NHBandPoisson
