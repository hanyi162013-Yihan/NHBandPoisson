module

public import NHBandPoisson.CrossoverArcCenterCanonicalPointwise
public import NHBandPoisson.CrossoverRankOneNormalFactorMeasurable

/-! The exact centered canonical arc observable is measurable in the
original positive and angular reference coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate

namespace NHBandPoisson

private theorem measurable_arcMatrixApply {Ω I J : Type*} [MeasurableSpace Ω]
    {A : Ω→Matrix I J ℂ} (hA : Measurable A) (i : I) (j : J) :
    Measurable (fun x ↦ A x i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)

private theorem measurable_arcMatrixAdd {Ω I J : Type*} [MeasurableSpace Ω]
    {A B : Ω→Matrix I J ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x+B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_arcMatrixApply hA i j).add (measurable_arcMatrixApply hB i j)

private theorem measurable_arcMatrixSub {Ω I J : Type*} [MeasurableSpace Ω]
    {A B : Ω→Matrix I J ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x-B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_arcMatrixApply hA i j).sub (measurable_arcMatrixApply hB i j)

private theorem measurable_arcMatrixMul {Ω I J K : Type*} [MeasurableSpace Ω] [Fintype J]
    {A : Ω→Matrix I J ℂ} {B : Ω→Matrix J K ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x*B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Finset.measurable_fun_sum _ fun k _ ↦
    (measurable_arcMatrixApply hA i k).mul (measurable_arcMatrixApply hB k j)

private theorem measurable_arcMatrixBlocks {Ω I J K L : Type*} [MeasurableSpace Ω]
    {A : Ω→Matrix I J ℂ} {B : Ω→Matrix I K ℂ} {C : Ω→Matrix L J ℂ} {D : Ω→Matrix L K ℂ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D) :
    Measurable (fun x ↦ Matrix.fromBlocks (A x) (B x) (C x) (D x)) := by
  apply Measurable.of_eval
  rintro (i|i)
  all_goals
    apply Measurable.of_eval
    rintro (j|j)
  exacts [measurable_arcMatrixApply hA i j,measurable_arcMatrixApply hB i j,
    measurable_arcMatrixApply hC i j,measurable_arcMatrixApply hD i j]

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "K" => (Fin 1×Fin 1)×Fin l
local notation "A" => K⊕(Fin 1×Fin 1)
local notation "S" => J⊕J
local notation "N" => Unit⊕Unit
local notation "Ω[" l "]" => RingIncrements (l+1)×(Fin (l+1)→ℝ)

private theorem measurable_crossoverArcMass {Ω : Type*} [MeasurableSpace Ω]
    {b : Ω→J→ℝ} (hb : Measurable b) :
    Measurable (fun x ↦ crossoverRankOnePhysicalMass (b x)) := by
  apply measurable_pi_iff.mpr
  intro i
  simp only [crossoverRankOnePhysicalMass,cyclicPrefixValues_eq_sum_prefixBonds]
  fun_prop

set_option maxHeartbeats 4500000 in
theorem measurable_crossoverArcActualCanonicalSource {Ω : Type*} [MeasurableSpace Ω]
    {b : Ω→J→ℝ} (hb : Measurable b) (a s : J→ℂ) :
    Measurable (fun x ↦ crossoverArcActualCanonicalSource (b x) a s) := by
  let e := crossoverRankOneModeSiteEquiv l
  let C (x : Ω) := crossoverRankOneModeStaircase (b x)
  let q (x : Ω) (i : J) := ginibreRingFrameNormalScale l*(Real.sqrt (crossoverRankOnePhysicalMass (b x) i):ℂ)
  have hMass := measurable_crossoverArcMass hb
  have hq (i : J) : Measurable (fun x ↦ q x i) := (Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply i).comp hMass).sqrt).const_mul _
  have hK : Measurable (fun x ↦ crossoverArcAmplitudeMeanKernel (q x)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [crossoverArcAmplitudeMeanKernel,Matrix.of_apply]
    split_ifs
    · have hm : Measurable (fun x ↦ crossoverArcAmplitudeNeighborMass (q x) i) := by
        unfold crossoverArcAmplitudeNeighborMass
        apply Finset.measurable_fun_sum
        intro v _
        split_ifs
        · exact (hq v).norm.pow_const 2
        · exact measurable_const
      exact ((hq i).mul (Complex.continuous_conj.measurable.comp (hq j))).div
        (Complex.continuous_ofReal.measurable.comp hm)
    · exact measurable_const
  have hStair : Measurable (fun x ↦ crossoverArcAmplitudeStaircase (q x)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [crossoverArcAmplitudeStaircase,Matrix.of_apply]
    split_ifs
    · exact (hq i).div (hq j)
    · exact measurable_const
  have hC : Measurable C := by
    have hEq (x : Ω) : C x=(crossoverArcAmplitudeStaircase (q x)).submatrix e e := by
      change crossoverRankOneModeStaircase (b x)=_
      rw [crossoverRankOneModeStaircase_eq_arcAmplitudeStaircase]
      congr 2
      funext i
      exact crossoverArcSchurAmplitude_apply (b x) i
    rw [show C=(fun x ↦ (crossoverArcAmplitudeStaircase (q x)).submatrix e e) from funext hEq]
    exact (continuous_id.matrix_submatrix e e).measurable.comp hStair
  have hEq (x : Ω) : crossoverArcActualCanonicalSource (b x) a s =
      Matrix.submatrix (Matrix.diagonal (s ∘ e)*C x+
        (Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel (q x))*crossoverArcAmplitudeStaircase (q x)).submatrix e e)
        e.symm e.symm := by
    dsimp only [crossoverArcActualCanonicalSource]
    rw [crossoverArcAmbientRankOneSource_mul_modeStaircase]
    have hqEq : (fun i : J ↦ (ginibreRingFrameNormalScale l •
        ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights (b x))) (i,0) 0)=q x :=
      funext (crossoverArcSchurAmplitude_apply (b x))
    rw [hqEq]
  simp_rw [hEq]
  have hProd := measurable_arcMatrixMul
    (measurable_arcMatrixMul (measurable_const (a:=Matrix.diagonal a))
      (measurable_arcMatrixSub (measurable_const (a:=(1:Matrix J J ℂ))) hK)) hStair
  have hIn := measurable_arcMatrixAdd
    (measurable_arcMatrixMul (measurable_const (a:=Matrix.diagonal (s ∘ e))) hC)
    ((continuous_id.matrix_submatrix e e).measurable.comp hProd)
  exact (continuous_id.matrix_submatrix e.symm e.symm).measurable.comp hIn

set_option maxHeartbeats 5500000 in
theorem measurable_crossoverArcCanonicalWeightedBorder {Ω : Type*} [MeasurableSpace Ω]
    {b y : Ω→J→ℝ} (hb : Measurable b) (hy : Measurable y)
    (g : J→ℂ) {D : Ω→Matrix S S ℂ} (hD : Measurable D)
    {Z : Ω→Matrix J J ℂ} (hZ : Measurable Z) :
    Measurable (fun x ↦ crossoverArcCanonicalWeightedBorder (b x) (y x) g (D x) (Z x)) := by
  let F (x : Ω) := crossoverRankOnePhysicalMass (b x)
  let u (x : Ω) := crossoverRankOneAngularScalar (y x)
  let v (x : Ω) := crossoverRankOnePositiveNormal (F x)
  let w (x : Ω) := crossoverRankOneReciprocalNormal (F x)
  have hF : Measurable F := measurable_crossoverArcMass hb
  have hu (i : J) : Measurable (fun x ↦ u x i) := by
    simp only [u,crossoverRankOneAngularScalar_eq_exp,cyclicPrefixValues_eq_sum_prefixBonds]
    fun_prop
  have hv (i : J) : Measurable (fun x ↦ (v x i:ℂ)) := by
    unfold v crossoverRankOnePositiveNormal
    fun_prop
  have hw (i : J) : Measurable (fun x ↦ (w x i:ℂ)) := by
    unfold w crossoverRankOneReciprocalNormal
    fun_prop
  let L (x : Ω) := Matrix.diagonal (Sum.elim (fun _ : J ↦ 1) (u x))
  let R (x : Ω) := Matrix.diagonal (Sum.elim (star ∘ u x) (fun _ : J ↦ 1))
  have hL : Measurable L := continuous_id.matrix_diagonal.measurable.comp <| measurable_pi_iff.mpr <|
    fun i ↦ Sum.recOn i (fun _ ↦ measurable_const) hu
  have hR : Measurable R := continuous_id.matrix_diagonal.measurable.comp <| measurable_pi_iff.mpr <|
    fun i ↦ Sum.recOn i (fun j ↦ Complex.continuous_conj.measurable.comp (hu j)) (fun _ ↦ measurable_const)
  let P (x : Ω) := crossoverPairedNormalColumns (fun i ↦ g i*(v x i:ℂ)) (fun i ↦ u x i*(w x i:ℂ))
  let Q (x : Ω) := crossoverPairedNormalColumns (fun i ↦ u x i*(g i*(v x i:ℂ))) (fun i ↦ (w x i:ℂ))
  have hC {s r : Ω→J→ℂ} (hs : ∀ i,Measurable (fun x ↦ s x i))
      (hr : ∀ i,Measurable (fun x ↦ r x i)) :
      Measurable (fun x ↦ crossoverPairedNormalColumns (s x) (r x)) := by
    apply Measurable.of_eval
    rintro (i|i)
    all_goals
      apply Measurable.of_eval
      rintro (j|j)
    exacts [hs i,measurable_const,measurable_const,hr i]
  have hP : Measurable P := hC (fun i ↦ (hv i).const_mul _) (fun i ↦ (hu i).mul (hw i))
  have hQ : Measurable Q := hC (fun i ↦ (hu i).mul ((hv i).const_mul _)) hw
  have hRes : Measurable (fun x ↦ ginibreResidualOffDiagonal (Z x)) :=
    measurable_arcMatrixBlocks measurable_const hZ
      ((continuous_id.matrix_conjTranspose.measurable.comp hZ).neg) measurable_const
  change Measurable (fun x ↦ Matrix.fromBlocks (D x+L x*ginibreResidualOffDiagonal (Z x)*R x) (P x) (Q x)ᴴ 0)
  exact measurable_arcMatrixBlocks (measurable_arcMatrixAdd hD (measurable_arcMatrixMul (measurable_arcMatrixMul hL hRes) hR))
    hP (continuous_id.matrix_conjTranspose.measurable.comp hQ) measurable_const

set_option maxHeartbeats 3500000 in
theorem measurable_crossoverArcCenterCanonicalReferenceValue (hl : 3≤l+1)
    (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ) (a R : J→ℂ) :
    Measurable (crossoverArcCenterCanonicalReferenceValue W w d m a R) := by
  let b (x : Ω[l]) := x.1.val
  let y (x : Ω[l]) (i : J) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let g (i : J) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let D (x : Ω[l]) := crossoverRankOneRegularSiteEdge (b x) (y x) R 0
  let Z (x : Ω[l]) := crossoverArcActualCanonicalSource (b x) (fun i ↦ ε*a i) (fun i ↦ (ε*w)*g i)
  have hb : Measurable b := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable y := measurable_pi_iff.mpr fun i ↦
    (((continuous_apply i).comp (continuous_crossoverRankOneScalarReference 0 W)).measurable.comp
      measurable_snd).add_const _
  have hD : Measurable D := measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy measurable_const
  have hZ : Measurable Z := measurable_crossoverArcActualCanonicalSource hb _ _
  have hB := measurable_crossoverArcCanonicalWeightedBorder hb hy g hD hZ
  have hJ := Complex.continuous_ofReal.measurable.comp
    (continuous_crossoverRankOnePhysicalReciprocalJacobian.measurable.comp hb)
  exact (hJ.mul ((continuous_id.matrix_det.measurable.comp hB).div
    (continuous_id.matrix_det.measurable.comp hD))).div_const _

end NHBandPoisson
