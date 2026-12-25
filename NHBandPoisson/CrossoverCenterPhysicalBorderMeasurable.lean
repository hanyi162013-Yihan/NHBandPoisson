module

public import NHBandPoisson.CrossoverCenterPhysicalUniformDeterminant
public import NHBandPoisson.GinibreClosedScalarMeasurable

/-! Measurability of the finite centered determinant, including the
ordered transfer, physical normal columns, and both gauges. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "U" => ComplexUnitary F
local notation "J" => Fin (l+1)
local notation "I" => J×P
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

private theorem centerBorder_measurable_inv
    {Ω Row : Type*} [MeasurableSpace Ω] [Fintype Row] [DecidableEq Row]
    {f : Ω→Matrix Row Row ℂ} (hf : Measurable f) :
    Measurable (fun ω ↦ (f ω)⁻¹) :=
  measurable_complexMatrixInverse.comp hf

private theorem centerBorder_measurable_star
    {Ω Row Col : Type*} [MeasurableSpace Ω] [Fintype Row] [Fintype Col]
    {f : Ω→Matrix Row Col ℂ} (hf : Measurable f) :
    Measurable (fun ω ↦ (f ω)ᴴ) := continuous_id.matrix_conjTranspose.measurable.comp hf

private theorem centerBorder_measurable_entry {Ω Row Col : Type*} [MeasurableSpace Ω]
    {f : Ω→Matrix Row Col ℂ} (hf : Measurable f) (i : Row) (j : Col) :
    Measurable (fun ω ↦ f ω i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)

private theorem centerBorder_measurable_mul {Ω Row Inner Col : Type*} [MeasurableSpace Ω]
    [Fintype Inner] {f : Ω→Matrix Row Inner ℂ} {g : Ω→Matrix Inner Col ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω*g ω) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    Finset.measurable_fun_sum _ (fun t _ ↦
      (centerBorder_measurable_entry hf i t).mul (centerBorder_measurable_entry hg t j))

private theorem centerBorder_measurable_smul {Ω Row Col : Type*} [MeasurableSpace Ω]
    {f : Ω→Matrix Row Col ℂ} (hf : Measurable f) (c : ℂ) :
    Measurable (fun ω ↦ c • f ω) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ (centerBorder_measurable_entry hf i j).const_mul c

private theorem centerBorder_measurable_sum {Ω Row Col T : Type*} [MeasurableSpace Ω]
    (s : Finset T) (f : T→Ω→Matrix Row Col ℂ) (hf : ∀ t∈s,Measurable (f t)) :
    Measurable (fun ω ↦ ∑ t∈s, f t ω) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [Matrix.sum_apply]
  exact Finset.measurable_fun_sum s (fun t ht ↦ centerBorder_measurable_entry (hf t ht) i j)

private theorem centerBorder_measurable_blocks
    {Ω Row Col K L : Type*} [MeasurableSpace Ω]
    {a : Ω→Matrix Row K ℂ} {b : Ω→Matrix Row L ℂ}
    {c : Ω→Matrix Col K ℂ} {d : Ω→Matrix Col L ℂ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) :
    Measurable (fun ω ↦ Matrix.fromBlocks (a ω) (b ω) (c ω) (d ω)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  rcases i with i|i <;> rcases j with j|j
  exacts [centerBorder_measurable_entry ha _ _,centerBorder_measurable_entry hb _ _,
    centerBorder_measurable_entry hc _ _,centerBorder_measurable_entry hd _ _]

private theorem centerBorder_measurable_tensor {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω→M} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω ⊗ₖ g ω) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (centerBorder_measurable_entry hf i.1 j.1).mul (centerBorder_measurable_entry hg i.2 j.2)

attribute [local fun_prop] centerBorder_measurable_inv centerBorder_measurable_star
  centerBorder_measurable_mul centerBorder_measurable_blocks centerBorder_measurable_tensor

set_option maxHeartbeats 3800000 in
theorem measurable_crossoverCenterPhysicalLiftedResidual_joint
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω→X} (hx : Measurable x)
    {D B : Ω → M} (hD : Measurable D) (hB : Measurable B) (σ : ℝ) :
    let Q (ω : Ω) := ginibreRingFrameNormalScale l •
      ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix (x ω))
    Measurable (fun ω ↦ ginibreRingResidualBySite (Q ω) ((σ:ℂ) • B ω) (D ω) σ*ginibreRingCutAmplitudeTransfer (Q ω)) := by
  intro Q
  let G (ω : Ω) (i : J) := (ginibreRingBlockRows (Q ω) i)ᴴ*ginibreRingBlockRows (Q ω) i
  let A₀ (ω : Ω) (i : J) := ginibreRingBlockRows (Q ω) i ⊗ₖ (1:M)
  have hRow (i : J) : Measurable (fun ω ↦ ginibreRingBlockRows (Q ω) i) := by
    change Measurable (fun ω ↦ ginibreRingFrameNormalScale l • (ginibreFramePhysicalPrefix (x ω) i)ᴴ)
    exact centerBorder_measurable_smul
      (centerBorder_measurable_star ((measurable_ginibreFramePhysicalPrefix i).comp hx)) _
  have hG (i : J) : Measurable (fun ω ↦ G ω i) :=
    centerBorder_measurable_mul (centerBorder_measurable_star (hRow i)) (hRow i)
  have hA₀ (i : J) : Measurable (fun ω ↦ A₀ ω i) :=
    centerBorder_measurable_tensor (hRow i) measurable_const
  have hPin (i j : J) : Measurable (fun ω ↦ crossoverPinnedSourceEntry ginibreRingOrdinaryWeight (G ω) (D ω) (B ω) 0 i j) := by
    let V (ω : Ω) := (∑ t,ginibreRingOrdinaryWeight i t • G ω t : M)
    have hV : Measurable V :=
      centerBorder_measurable_sum Finset.univ (fun t ω ↦ ginibreRingOrdinaryWeight i t • G ω t)
        (fun t _ ↦ centerBorder_measurable_smul (hG t) _)
    have hTerm (t : J) : Measurable (fun ω ↦ if j < t then (B ω*(V ω)⁻¹*G ω t) ⊗ₖ (1:M) else 0) := by
      by_cases hj : j < t
      · simp only [hj,ite_true]
        exact centerBorder_measurable_tensor
          (centerBorder_measurable_mul (centerBorder_measurable_mul hB
            (centerBorder_measurable_inv hV)) (hG t)) measurable_const
      · simp only [hj,ite_false,measurable_const]
    have hSum := centerBorder_measurable_sum Finset.univ _ fun t _ ↦
      centerBorder_measurable_smul (hTerm t) (ginibreRingOrdinaryWeight i t)
    have hLead : Measurable (fun ω : Ω ↦ if j < i then (1:M) ⊗ₖ D ω else (0:H)) := by
      by_cases hi : j < i
      · simpa only [hi,ite_true] using centerBorder_measurable_tensor (f:=fun _ : Ω ↦ (1:M)) measurable_const hD
      · simp only [hi,ite_false,measurable_const]
    have hSub : Measurable (fun ω : Ω ↦ (if j < i then (1:M) ⊗ₖ D ω else (0:H))-
        ∑ t,ginibreRingOrdinaryWeight i t • (if j < t then (B ω*(V ω)⁻¹*G ω t) ⊗ₖ (1:M) else 0)) :=
      Measurable.of_eval fun p ↦ Measurable.of_eval fun q ↦
        (centerBorder_measurable_entry hLead p q).sub (centerBorder_measurable_entry hSum p q)
    simpa only [crossoverPinnedSourceEntry,Pi.zero_apply,zero_smul,sub_zero,V] using hSub
  simp_rw [← ginibreRingSpatialResidualBySite_zero,
    ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource]
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have h : Measurable (fun ω ↦ A₀ ω i.1*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight (G ω)
      (D ω) (B ω) 0 i.1 j.1*(A₀ ω j.1)⁻¹) :=
    centerBorder_measurable_mul (centerBorder_measurable_mul (hA₀ i.1) (hPin i.1 j.1))
      (centerBorder_measurable_inv (hA₀ j.1))
  exact (centerBorder_measurable_entry h i.2 j.2).const_mul _

theorem measurable_crossoverCenterPhysicalLiftedResidual
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω→X} (hx : Measurable x)
    (D B : M) (σ : ℝ) :
    let Q (ω : Ω) := ginibreRingFrameNormalScale l •
      ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix (x ω))
    Measurable (fun ω ↦ ginibreRingResidualBySite (Q ω) ((σ:ℂ) • B) D σ*ginibreRingCutAmplitudeTransfer (Q ω)) :=
  measurable_crossoverCenterPhysicalLiftedResidual_joint hx
    (D:=fun _ ↦ D) (B:=fun _ ↦ B) measurable_const measurable_const σ

set_option maxHeartbeats 5850000 in
theorem measurable_crossoverPhysicalCalibratedBorderDeterminant_joint
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω→X} {y : Ω→J→U} {R : Ω→J→M}
    (hx : Measurable x) (hy : Measurable y) (hR : Measurable R) (W : ℝ) (a r s : ℂ) (hs : s≠0)
    {D B : Ω → M} (hD : Measurable D) (hB : Measurable B) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let G (ω : Ω) := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x ω))
      (ginibrePhysicalFrameForward (x ω)) (R ω) (y ω) a
    let Q (ω : Ω) := ginibreRingFrameNormalScale l •
      ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix (x ω))
    let Z (ω : Ω) := ginibreRingResidualBySite (Q ω) ((σ:ℂ) • B ω) (D ω) σ*ginibreRingCutAmplitudeTransfer (Q ω)
    Measurable (fun ω ↦ (1+crossoverPhysicalCalibratedPerturbation (x ω) (y ω) (G ω) (Z ω) r s).det) := by
  intro σ G Q Z
  let h (ω : Ω) := ginibreFramePhysicalPrefix (x ω)
  let V (ω : Ω) := (ginibreRingSiteFlavorUnitary (y ω)).val
  let C (ω : Ω) := crossoverPhysicalRawNormals (x ω)
  have hH (i : J) : Measurable (fun ω ↦ h ω i) := (measurable_ginibreFramePhysicalPrefix i).comp hx
  have hG : Measurable G := (measurable_ginibreRingAugmented_physical a hx hR hy).2
  have hZ : Measurable Z := measurable_crossoverCenterPhysicalLiftedResidual_joint hx hD hB σ
  have hU (i : J) : Measurable (fun ω ↦ (y ω i).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp hy)
  have hV : Measurable V := by
    simp_rw [V,ginibreRingSiteFlavorUnitary_eq_crossoverFrameDiagonal]
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    change Measurable (fun ω ↦ ginibreRingCausalSpatialBlock
      (crossoverFrameDiagonal (fun t ↦ (1:M) ⊗ₖ (y ω t).val)) i.1 j.1 i.2 j.2)
    simp_rw [crossoverFrameDiagonal_spatialBlock]
    by_cases hij : i.1=j.1
    · simp only [hij,ite_true]
      exact centerBorder_measurable_entry (centerBorder_measurable_tensor measurable_const (hU j.1)) _ _
    · simp only [hij,ite_false,measurable_const]
  have hNorm (f : Ω→J→H) (hf : ∀ i,Measurable (fun ω ↦ f ω i)) :
      Measurable (fun ω ↦ crossoverBlockCausalOuterLeft (f ω)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ centerBorder_measurable_entry (hf i.1) i.2 j
  have hC : Measurable C := by
    simp_rw [C,crossoverPhysicalRawNormals_eq_blocks]
    apply centerBorder_measurable_blocks
    · apply hNorm
      intro i
      exact centerBorder_measurable_smul
        (centerBorder_measurable_tensor (centerBorder_measurable_star (hH i)) measurable_const) _
    · exact measurable_const
    · exact measurable_const
    · apply hNorm
      intro i
      exact centerBorder_measurable_smul
        (centerBorder_measurable_tensor (centerBorder_measurable_inv (hH i)) measurable_const) _
  have hE : Measurable (fun ω ↦ crossoverPhysicalGaugedResidual (y ω) (Z ω)) := by
    change Measurable (fun ω ↦ Matrix.fromBlocks (0:Matrix I I ℂ) (Z ω) (-(V ω*(Z ω)ᴴ*(V ω)ᴴ)) 0)
    apply centerBorder_measurable_blocks measurable_const hZ ?_ measurable_const
    exact continuous_neg.measurable.comp (centerBorder_measurable_mul
      (centerBorder_measurable_mul hV (centerBorder_measurable_star hZ)) (centerBorder_measurable_star hV))
  let L (ω : Ω) := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary (y ω))).val
  let P₀ (ω : Ω) := (ginibreAugmentedRightUnitary (ginibreRingSiteFlavorUnitary (y ω))).val
  have hL : Measurable L := centerBorder_measurable_blocks measurable_const measurable_const measurable_const hV
  have hP₀ : Measurable P₀ :=
    centerBorder_measurable_blocks (centerBorder_measurable_star hV) measurable_const measurable_const measurable_const
  have hRaw : Measurable (fun ω ↦ crossoverPhysicalGaugedBorderNormalized (x ω) (y ω) (G ω) (Z ω)) := by
    apply centerBorder_measurable_blocks measurable_const
      (centerBorder_measurable_mul (centerBorder_measurable_star hC) hP₀)
      (centerBorder_measurable_mul (centerBorder_measurable_inv hG) (centerBorder_measurable_mul hL hC))
      (centerBorder_measurable_mul (centerBorder_measurable_inv hG) hE)
  have hDet (ω : Ω) :
      (1+crossoverPhysicalCalibratedPerturbation (x ω) (y ω) (G ω) (Z ω) r s).det=
        (((2/3:ℂ)*r)^Fintype.card (F×F))*
          (1+crossoverPhysicalGaugedBorderNormalized (x ω) (y ω) (G ω) (Z ω)).det := by
    exact det_one_add_crossoverCalibratedBorder r s hs _
      (crossoverPhysicalBalancedFrame_det_isUnit (h ω) (ginibreFramePhysicalPrefix_isUnit_det (x ω)) (y ω) hs) _ _ _
  simp_rw [hDet]
  let N := (P⊕P)⊕(I⊕I)
  have hDetAdd : Continuous (fun T : Matrix N N ℂ ↦ (1+T).det) :=
    (continuous_const.add continuous_id).matrix_det
  exact (hDetAdd.measurable.comp hRaw).const_mul _

theorem measurable_crossoverCenterPhysicalBorderDeterminant_joint
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω→X} {y : Ω→J→U} {R : Ω→J→M}
    (hx : Measurable x) (hy : Measurable y) (hR : Measurable R) (W : ℝ)
    {D B : Ω → M} (hD : Measurable D) (hB : Measurable B) :
    Measurable (fun ω ↦ crossoverCenterPhysicalBorderDeterminant (x ω) (y ω) (R ω) W (D ω) (B ω)) :=
  measurable_crossoverPhysicalCalibratedBorderDeterminant_joint hx hy hR W 0 1
    (Real.sqrt (3/2:ℝ):ℂ) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') hD hB

theorem measurable_crossoverCenterPhysicalBorderDeterminant
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω→X} {y : Ω→J→U} {R : Ω→J→M}
    (hx : Measurable x) (hy : Measurable y) (hR : Measurable R) (W : ℝ) (D B : M) :
    Measurable (fun ω ↦ crossoverCenterPhysicalBorderDeterminant (x ω) (y ω) (R ω) W D B) :=
  measurable_crossoverCenterPhysicalBorderDeterminant_joint hx hy hR W
    (D:=fun _ ↦ D) (B:=fun _ ↦ B) measurable_const measurable_const

end NHBandPoisson
