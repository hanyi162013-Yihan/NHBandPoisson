module

public import NHBandPoisson.CrossoverCholeskySequentialHaarFactors
public import NHBandPoisson.CrossoverCholeskyRebasedExtension
public import NHBandPoisson.CrossoverConeEndpointDensityUniqueness

/-! The product of the sequential shear Jacobians gives a left
Haar measure in the recursive endpoint coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverCholeskyEndpointLeftTranslate : (k : ℕ)→Y[k]→Y[k]→Y[k]
  | 0 => fun p q ↦ p+q
  | k+1 => fun p q ↦
      let A := (crossoverCholeskyStateFromEndpoints k p.1).2
      let B := (Real.exp p.2.1:ℂ) • A⁻¹
      (crossoverCholeskyEndpointLeftTranslate k p.1 q.1,(p.2.1+q.2.1,
        p.2.2+gaussianMatrixReadout (gaussianComplexMatrixRealification Bᴴ) q.2.2))

theorem measurable_crossoverCholeskyEndpointLeftTranslate (k : ℕ) (p : Y[k]) :
    Measurable (crossoverCholeskyEndpointLeftTranslate k p) := by
  induction k with
  | zero => exact measurable_const.add measurable_id
  | succ k ih =>
    let A := (crossoverCholeskyStateFromEndpoints k p.1).2
    let B := (Real.exp p.2.1:ℂ) • A⁻¹
    have hB : Measurable (fun q : E[k+1] ↦ gaussianMatrixReadout (gaussianComplexMatrixRealification Bᴴ) q) :=
      (continuous_gaussianMatrixReadout_joint.comp
        (continuous_const.prodMk continuous_id : Continuous (fun x : E[k+1] ↦ (gaussianComplexMatrixRealification Bᴴ,x)))).measurable
    exact (ih p.1 |>.comp measurable_fst).prodMk
      ((measurable_const.add measurable_snd.fst).prodMk (measurable_const.add (hB.comp measurable_snd.snd)))

theorem crossoverCholeskyEndpointLeftTranslate_log (k : ℕ) (p q : Y[k]) :
    (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointLeftTranslate k p q)).1=
      (crossoverCholeskyStateFromEndpoints k p).1+(crossoverCholeskyStateFromEndpoints k q).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold crossoverCholeskyEndpointLeftTranslate crossoverCholeskyStateFromEndpoints crossoverCholeskyTerminalStateExtend
    funext i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last,Pi.add_apply]
    | cast i => simpa only [Fin.snoc_castSucc,Pi.add_apply] using congrFun (ih p.1 q.1) i

private theorem crossoverConjugateShearReadout_add {k : ℕ} (x y : E[k]) :
    crossoverConjugateShearReadout (x+y)=crossoverConjugateShearReadout x+crossoverConjugateShearReadout y := by
  funext i
  apply Complex.ext <;> simp [crossoverConjugateShearReadout,PiLp.add_apply]
  ring

theorem crossoverCholeskyEndpointLeftTranslate_matrix (k : ℕ) (p q : Y[k]) :
    (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointLeftTranslate k p q)).2=
      (crossoverCholeskyStateFromEndpoints k p).2*(crossoverCholeskyStateFromEndpoints k q).2 := by
  induction k with
  | zero =>
    ext i j
    change (Real.exp (p+q):ℂ)=∑ _ : Fin 1,(Real.exp p:ℂ)*(Real.exp q:ℂ)
    simp [Real.exp_add,Complex.ofReal_mul]
  | succ k ih =>
    let j := k+1
    let A := (crossoverCholeskyStateFromEndpoints k p.1).2
    let B := (crossoverCholeskyStateFromEndpoints k q.1).2
    let u := crossoverConjugateShearReadout p.2.2
    let v := crossoverConjugateShearReadout q.2.2
    let C := (Real.exp p.2.1:ℂ) • A⁻¹
    let e : Fin j⊕Fin 1≃Fin (j+1) := finSumFinEquiv
    have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
      unfold A
      rw [det_crossoverCholeskyStateFromEndpoints]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    have hRead : crossoverConjugateShearReadout
        (gaussianMatrixReadout (gaussianComplexMatrixRealification Cᴴ) q.2.2) = v ᵥ* C := by
      exact crossoverConjugateShearPath_rightTransport C (ContinuousMap.const unitInterval q.2.2) 0
    change (crossoverTriangularRowMatrix j
      ((crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointLeftTranslate k p.1 q.1)).2,
        p.2.1+q.2.1,crossoverConjugateShearReadout (p.2.2+gaussianMatrixReadout
          (gaussianComplexMatrixRealification Cᴴ) q.2.2))).submatrix e.symm e.symm =
      (crossoverTriangularRowMatrix j (A,p.2.1,u)).submatrix e.symm e.symm *
        (crossoverTriangularRowMatrix j (B,q.2.1,v)).submatrix e.symm e.symm
    rw [ih,Matrix.submatrix_mul_equiv,crossoverTriangularRowMatrix_mul j A B hA,
      crossoverConjugateShearReadout_add,hRead]
    unfold C
    rw [Matrix.vecMul_smul]

theorem continuous_crossoverCholeskyEndpointLeftTranslate (k : ℕ) :
    Continuous (fun p : Y[k]×Y[k] ↦ crossoverCholeskyEndpointLeftTranslate k p.1 p.2) := by
  induction k with
  | zero => exact continuous_fst.add continuous_snd
  | succ k ih =>
    let A (p : Y[k+1]×Y[k+1]) := (crossoverCholeskyStateFromEndpoints k p.1.1).2
    let C (p : Y[k+1]×Y[k+1]) := (Real.exp p.1.2.1:ℂ) • (A p)⁻¹
    have hA : Continuous A := ((continuous_crossoverCholeskyStateFromEndpoints k).comp continuous_fst.fst).snd
    have hInv : Continuous (fun p ↦ (A p)⁻¹) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      apply (continuousAt_matrix_inv (A p) ?_).comp (f:=A) hA.continuousAt
      rw [Ring.inverse_eq_inv']
      apply continuousAt_inv₀
      unfold A
      rw [det_crossoverCholeskyStateFromEndpoints]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hC : Continuous C := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst.snd.fst)).smul hInv
    have hW := continuous_gaussianComplexMatrixRealification.comp hC.matrix_conjTranspose
    have hZ := continuous_gaussianMatrixReadout_joint.comp (hW.prodMk continuous_snd.snd.snd)
    exact (ih.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      ((continuous_fst.snd.fst.add continuous_snd.snd.fst).prodMk (continuous_fst.snd.snd.add hZ))

theorem crossoverCholeskyEndpointLeftTranslate_assoc (k : ℕ) (p q r : Y[k]) :
    crossoverCholeskyEndpointLeftTranslate k (crossoverCholeskyEndpointLeftTranslate k p q) r=
      crossoverCholeskyEndpointLeftTranslate k p (crossoverCholeskyEndpointLeftTranslate k q r) := by
  apply injective_crossoverCholeskyStateFromEndpoints_matrix k
  change (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointLeftTranslate k
    (crossoverCholeskyEndpointLeftTranslate k p q) r)).2=
      (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointLeftTranslate k p
        (crossoverCholeskyEndpointLeftTranslate k q r))).2
  simp only [crossoverCholeskyEndpointLeftTranslate_matrix,Matrix.mul_assoc]

def crossoverCholeskyEndpointHaarMultiplier (k : ℕ) (p : Y[k]) : ℝ :=
  Real.exp (∑ i : Fin (k+1),2*((k:ℝ)-2*i.val)*(crossoverCholeskyStateFromEndpoints k p).1 i)

theorem crossoverCholeskyEndpointHaarMultiplier_succ (k : ℕ) (p : Y[k+1]) :
    crossoverCholeskyEndpointHaarMultiplier (k+1) p=crossoverCholeskyEndpointHaarMultiplier k p.1*
      Real.exp (2*((∑ i,(crossoverCholeskyStateFromEndpoints k p.1).1 i)-((k+1:ℕ):ℝ)*p.2.1)) := by
  unfold crossoverCholeskyEndpointHaarMultiplier
  rw [← Real.exp_add]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [crossoverCholeskyStateFromEndpoints,crossoverCholeskyTerminalStateExtend,Fin.snoc_castSucc,
    Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
  push_cast
  have hSum : (∑ i : Fin (k+1),2*((k:ℝ)+1-2*i.val)*(crossoverCholeskyStateFromEndpoints k p.1).1 i)=
      (∑ i : Fin (k+1),2*((k:ℝ)-2*i.val)*(crossoverCholeskyStateFromEndpoints k p.1).1 i)+
        2*(∑ i : Fin (k+1),(crossoverCholeskyStateFromEndpoints k p.1).1 i) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hSum]
  ring

theorem map_crossoverCholeskyEndpointLeftTranslate_volume (k : ℕ) (p : Y[k]) :
    (crossoverCholeskyEndpointVolume k).map (crossoverCholeskyEndpointLeftTranslate k p)=
      ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k p) • crossoverCholeskyEndpointVolume k := by
  induction k with
  | zero =>
    change (volume:Measure ℝ).map (fun q ↦ p+q)=ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier 0 p) • volume
    rw [map_add_left_eq_self]
    simp [crossoverCholeskyEndpointHaarMultiplier]
  | succ k ih =>
    let A := (crossoverCholeskyStateFromEndpoints k p.1).2
    let C := (Real.exp p.2.1:ℂ) • A⁻¹
    let F (q : ℝ) := p.2.1+q
    let G (q : E[k+1]) := p.2.2+gaussianMatrixReadout (gaussianComplexMatrixRealification Cᴴ) q
    let K := crossoverCholeskyEndpointLeftTranslate k p.1
    have hF : Measurable F := measurable_const.add measurable_id
    have hG : Measurable G := measurable_const.add ((continuous_gaussianMatrixReadout_joint.comp
      (continuous_const.prodMk continuous_id : Continuous (fun h : E[k+1] ↦ (gaussianComplexMatrixRealification Cᴴ,h)))).measurable)
    have hStep := map_crossoverCholeskySequentialLeftShear_volume k p.1 p.2.1 p.2.2
    have hPos : 0≤crossoverCholeskyEndpointHaarMultiplier k p.1 := Real.exp_nonneg _
    change ((crossoverCholeskyEndpointVolume k).prod ((volume:Measure ℝ).prod (volume:Measure E[k+1]))).map
      (Prod.map K (Prod.map F G))=_
    rw [← Measure.map_prod_map _ _ (measurable_crossoverCholeskyEndpointLeftTranslate k p.1) (hF.prodMap hG),
      ← Measure.map_prod_map _ _ hF hG,ih,map_add_left_eq_self,hStep,crossoverCholeskyEndpointHaarMultiplier_succ,
      ENNReal.ofReal_mul hPos,Measure.prod_smul_left,Measure.prod_smul_right,
      Measure.prod_smul_right,smul_smul]
    rfl

theorem crossoverCholeskyEndpointHaarMultiplier_leftTranslate (k : ℕ) (p q : Y[k]) :
    crossoverCholeskyEndpointHaarMultiplier k (crossoverCholeskyEndpointLeftTranslate k p q)=
      crossoverCholeskyEndpointHaarMultiplier k p*crossoverCholeskyEndpointHaarMultiplier k q := by
  unfold crossoverCholeskyEndpointHaarMultiplier
  rw [crossoverCholeskyEndpointLeftTranslate_log]
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,Real.exp_add]

def crossoverCholeskySequentialHaarMeasure (k : ℕ) : Measure Y[k] :=
  (crossoverCholeskyEndpointVolume k).withDensity (fun q ↦ ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k q))

theorem continuous_crossoverCholeskyEndpointHaarMultiplier (k : ℕ) :
    Continuous (crossoverCholeskyEndpointHaarMultiplier k) := by
  unfold crossoverCholeskyEndpointHaarMultiplier
  apply Real.continuous_exp.comp
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_crossoverCholeskyStateFromEndpoints k).fst).const_mul _

instance (k : ℕ) : IsLocallyFiniteMeasure (crossoverCholeskyEndpointVolume k) := by
  induction k with
  | zero => exact inferInstanceAs (IsLocallyFiniteMeasure (volume:Measure ℝ))
  | succ k ih =>
    let := ih
    change IsLocallyFiniteMeasure ((crossoverCholeskyEndpointVolume k).prod ((volume:Measure ℝ).prod (volume:Measure E[k+1])))
    infer_instance

instance (k : ℕ) : IsLocallyFiniteMeasure (crossoverCholeskySequentialHaarMeasure k) := by
  constructor
  intro p
  let μ := crossoverCholeskyEndpointVolume k
  let w := crossoverCholeskyEndpointHaarMultiplier k
  let C := w p+1
  obtain ⟨s,hps,hs,hfin⟩ := μ.exists_isOpen_measure_lt_top p
  let U := s∩w ⁻¹' (Iio C)
  have hU : IsOpen U := hs.inter (isOpen_Iio.preimage (continuous_crossoverCholeskyEndpointHaarMultiplier k))
  have hp : p∈U := ⟨hps,lt_add_one _⟩
  have hμ : μ U<⊤ := (measure_mono inter_subset_left).trans_lt hfin
  refine ⟨U,hU.mem_nhds hp,?_⟩
  rw [crossoverCholeskySequentialHaarMeasure,withDensity_apply _ hU.measurableSet]
  change (∫⁻ q in U,ENNReal.ofReal (w q) ∂μ)<⊤
  have hBound : (∫⁻ q in U,ENNReal.ofReal (w q) ∂μ)≤∫⁻ _ in U,ENNReal.ofReal C ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with q hq
    exact ENNReal.ofReal_le_ofReal hq.2.le
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hBound
  exact hBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ)

instance (k : ℕ) : (crossoverCholeskySequentialHaarMeasure k).IsOpenPosMeasure := by
  constructor
  intro s hs hne
  rw [crossoverCholeskySequentialHaarMeasure,withDensity_apply _ hs.measurableSet,← pos_iff_ne_zero]
  let w := crossoverCholeskyEndpointHaarMultiplier k
  have hw : Measurable (fun q ↦ ENNReal.ofReal (w q)) :=
    (continuous_crossoverCholeskyEndpointHaarMultiplier k).measurable.ennreal_ofReal
  rw [setLIntegral_pos_iff hw]
  have hSupp : Function.support (fun q ↦ ENNReal.ofReal (w q))=univ :=
    eq_univ_of_forall (fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  rw [hSupp,univ_inter]
  exact hs.measure_pos _ hne

theorem map_crossoverCholeskyEndpointLeftTranslate_haar (k : ℕ) (p : Y[k]) :
    (crossoverCholeskySequentialHaarMeasure k).map (crossoverCholeskyEndpointLeftTranslate k p)=
      crossoverCholeskySequentialHaarMeasure k := by
  let L := crossoverCholeskyEndpointLeftTranslate k p
  let μ := crossoverCholeskyEndpointVolume k
  let c := ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k p)
  let d (q : Y[k]) := ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k q)
  have hL : Measurable L := measurable_crossoverCholeskyEndpointLeftTranslate k p
  have hPos (q : Y[k]) : 0<crossoverCholeskyEndpointHaarMultiplier k q := Real.exp_pos _
  have hc : c≠0 := (ENNReal.ofReal_pos.mpr (hPos p)).ne'
  have hct : c≠⊤ := ENNReal.ofReal_ne_top
  have hd : Measurable d := by
    unfold d crossoverCholeskyEndpointHaarMultiplier
    apply Measurable.ennreal_ofReal
    apply Real.continuous_exp.measurable.comp
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul ((measurable_pi_apply j).comp
      (measurable_crossoverCholeskyStateFromEndpoints k).fst)
  have hMul (q : Y[k]) : d (L q)=c*d q := by
    unfold d L c
    rw [crossoverCholeskyEndpointHaarMultiplier_leftTranslate,ENNReal.ofReal_mul (hPos p).le]
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ q,f q ∂(μ.withDensity d).map L)=(∫⁻ q,f q ∂μ.withDensity d)
  rw [lintegral_map hf hL]
  change (∫⁻ q,(f ∘ L) q ∂μ.withDensity d)=(∫⁻ q,f q ∂μ.withDensity d)
  rw [lintegral_withDensity_eq_lintegral_mul _ hd (hf.comp hL),
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  let g (q : Y[k]) := d q*f q
  have hg : Measurable g := hd.mul hf
  calc
    (∫⁻ q,d q*f (L q) ∂μ)=∫⁻ q,c⁻¹*g (L q) ∂μ := by
      apply lintegral_congr
      intro q
      unfold g
      rw [hMul,← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hc hct,one_mul]
    _=c⁻¹*(∫⁻ q,g q ∂μ.map L) := by
      change (∫⁻ q,c⁻¹*(g ∘ L) q ∂μ)=_
      rw [lintegral_const_mul _ (hg.comp hL),lintegral_map hg hL]
      rfl
    _=∫⁻ q,d q*f q ∂μ := by
      rw [map_crossoverCholeskyEndpointLeftTranslate_volume k p,lintegral_smul_measure,smul_eq_mul,
        ← mul_assoc,ENNReal.inv_mul_cancel hc hct,one_mul]

end NHBandPoisson
