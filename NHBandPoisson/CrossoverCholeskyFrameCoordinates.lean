module

public import NHBandPoisson.CrossoverConeInvariantVolume
public import NHBandPoisson.GinibreFrameTriangularHaar
public import NHBandPoisson.GinibreComplexRowVolume

/-! The sequential endpoints and the positive-frame chart describe the
same triangular matrix. Their logarithmic diagonal coordinates differ
by a factor of two. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "H[" k "]" => HermitianMatrixCoordinates k
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverCholeskyFrameCoordinates : (k : ℕ)→Y[k]→H[k+1]
  | 0 => fun a ↦ (fun _ ↦ 2*a, 0)
  | k+1 => fun p ↦ (hermitianLastCoordinateSplitEquiv (k+1)).symm
      (2*p.2.1,((ginibreComplexColumnRealificationEquiv (Fin (k+1))).symm p.2.2,
        crossoverCholeskyFrameCoordinates k p.1))

theorem measurable_crossoverCholeskyFrameCoordinates (k : ℕ) :
    Measurable (crossoverCholeskyFrameCoordinates k) := by
  induction k with
  | zero => exact (measurable_pi_iff.mpr fun _ ↦ measurable_const.mul measurable_id).prodMk measurable_const
  | succ k ih =>
    exact (hermitianLastCoordinateSplitEquiv (k+1)).symm.measurable.comp
      ((measurable_const.mul measurable_snd.fst).prodMk
        (((ginibreComplexColumnRealificationEquiv (Fin (k+1))).symm.measurable.comp measurable_snd.snd).prodMk
          (ih.comp measurable_fst)))

theorem crossoverCholeskyFrameCoordinates_log (k : ℕ) (p : Y[k]) (i : Fin (k+1)) :
    (crossoverCholeskyFrameCoordinates k p).1 i=2*(crossoverCholeskyStateFromEndpoints k p).1 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j := k+1
    let e := hermitianLastCoordinateSplitEquiv j
    let z := (ginibreComplexColumnRealificationEquiv (Fin j)).symm p.2.2
    let x := crossoverCholeskyFrameCoordinates k p.1
    have h := e.apply_symm_apply (2*p.2.1,(z,x))
    change e (crossoverCholeskyFrameCoordinates (k+1) p)=(2*p.2.1,(z,x)) at h
    rw [hermitianLastCoordinateSplitEquiv_apply] at h
    induction i using Fin.lastCases with
    | last =>
      simpa only [crossoverCholeskyStateFromEndpoints,crossoverCholeskyTerminalStateExtend,Fin.snoc_last] using
        congrArg Prod.fst h
    | cast i =>
      have hPart := congrArg (fun y : ℝ×((Fin j→ℂ)×H[j]) ↦ y.2.2.1 i) h
      change (crossoverCholeskyFrameCoordinates (k+1) p).1 i.castSucc=x.1 i at hPart
      rw [hPart]
      simpa only [crossoverCholeskyStateFromEndpoints,crossoverCholeskyTerminalStateExtend,Fin.snoc_castSucc,
        x] using ih p.1 i

private theorem star_ginibreComplexColumnRealificationEquiv_symm {k : ℕ}
    (z : EuclideanSpace ℝ (Fin k×Fin 2)) :
    star ((ginibreComplexColumnRealificationEquiv (Fin k)).symm z)=crossoverConjugateShearReadout z := by
  let u := (ginibreComplexColumnRealificationEquiv (Fin k)).symm z
  have hu : ginibreComplexVectorRealification u=z := by
    rw [← ginibreComplexColumnRealificationEquiv_apply]
    exact (ginibreComplexColumnRealificationEquiv (Fin k)).apply_symm_apply z
  funext i
  change star (u i)=star (Complex.mk (z (i,0)) (z (i,1)))
  congr 1
  apply Complex.ext
  · exact congrArg (fun w : EuclideanSpace ℝ (Fin k×Fin 2) ↦ w (i,0)) hu
  · exact congrArg (fun w : EuclideanSpace ℝ (Fin k×Fin 2) ↦ w (i,1)) hu

theorem ginibreFrameTriangular_crossoverCholeskyFrameCoordinates (k : ℕ) (p : Y[k]) :
    ginibreFrameTriangular (crossoverCholeskyFrameCoordinates k p)=(crossoverCholeskyStateFromEndpoints k p).2 := by
  induction k with
  | zero =>
    ext a b
    fin_cases a; fin_cases b
    rw [ginibreFrameTriangular_diag]
    change (Real.exp (2*p/2):ℂ)=(Real.exp p:ℂ)
    congr 2
    ring
  | succ k ih =>
    let j := k+1
    let e : Fin j⊕Fin 1 ≃ Fin (j+1) := finSumFinEquiv
    let z := (ginibreComplexColumnRealificationEquiv (Fin j)).symm p.2.2
    let x := crossoverCholeskyFrameCoordinates k p.1
    apply (Function.LeftInverse.injective (g:=fun A ↦ Matrix.submatrix A e.symm e.symm)
      (f:=fun A ↦ Matrix.submatrix A e e) (fun A ↦ by ext a b; simp [Matrix.submatrix_apply]))
    change (ginibreFrameTriangular ((hermitianLastCoordinateSplitEquiv j).symm (2*p.2.1,(z,x)))).submatrix e e=
      ((crossoverCholeskyTerminalStateExtend j (crossoverCholeskyStateFromEndpoints k p.1) p.2.1 p.2.2).2).submatrix e e
    rw [ginibreFrameTriangular_splitLast,star_ginibreComplexColumnRealificationEquiv_symm]
    simp only [x,ih,crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,e,
      Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id]
    congr 1
    ext a b
    have hab : a=b := Subsingleton.elim _ _
    subst b
    simp only [Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    congr 2
    ring

theorem crossoverCholeskyFrameCoordinates_haarMultiplier (k : ℕ) (p : Y[k]) :
    Real.exp (ginibreFrameHaarLogDensity (crossoverCholeskyFrameCoordinates k p))=
      crossoverCholeskyEndpointHaarMultiplier k p := by
  unfold ginibreFrameHaarLogDensity crossoverCholeskyEndpointHaarMultiplier
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [crossoverCholeskyFrameCoordinates_log]
  push_cast
  ring

private theorem map_volume_crossoverCholeskyFrameCoordinates_double :
    (volume:Measure ℝ).map (fun x ↦ 2*x)=(2:ℝ≥0∞)⁻¹ • volume := by
  rw [Real.map_volume_mul_left (by norm_num : (2:ℝ)≠0),abs_of_nonneg (by positivity)]
  congr 1
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private theorem map_volume_crossoverCholeskyFrameCoordinates_zero :
    (crossoverCholeskyEndpointVolume 0).map (crossoverCholeskyFrameCoordinates 0)=
      (2:ℝ≥0∞)⁻¹ • (volume:Measure H[1]) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  let F (a : ℝ) : H[1] := (e.symm a,0)
  have hF : Measurable F := e.symm.measurable.prodMk measurable_const
  have hE := (volume_preserving_funUnique (Fin 1) ℝ).symm e
  have hEmpty : IsEmpty (FlagLowerEntry 1) := by
    refine ⟨fun p ↦ ?_⟩
    have h := p.2.property
    exact (lt_irrefl p.1) (by simpa only [Subsingleton.elim p.2.val p.1] using h)
  have hMap : (volume:Measure ℝ).map F = volume := by
    rw [Measure.volume_eq_prod,Measure.volume_pi_eq_dirac (0:FlagLowerEntry 1→ℂ),Measure.prod_dirac]
    let J (x : Fin 1→ℝ) : H[1] := (x,0)
    change (volume:Measure ℝ).map (J ∘ e.symm) = (volume:Measure (Fin 1→ℝ)).map J
    rw [← Measure.map_map measurable_prodMk_right e.symm.measurable,hE.map_eq]
    rfl
  change (volume:Measure ℝ).map (F ∘ fun r ↦ 2*r)=_
  have hDouble : Measurable (fun r : ℝ ↦ 2*r) := measurable_const.mul measurable_id
  rw [← Measure.map_map hF hDouble,map_volume_crossoverCholeskyFrameCoordinates_double,
    Measure.map_smul _ hF.aemeasurable,hMap]

theorem map_crossoverCholeskyEndpointVolume_frameCoordinates (k : ℕ) :
    (crossoverCholeskyEndpointVolume k).map (crossoverCholeskyFrameCoordinates k)=
      ((2:ℝ≥0∞)⁻¹)^(k+1) • (volume:Measure H[k+1]) := by
  induction k with
  | zero => simpa only [zero_add,pow_one] using map_volume_crossoverCholeskyFrameCoordinates_zero
  | succ k ih =>
    let j := k+1
    let X := H[j]
    let Z := Fin j→ℂ
    let E := EuclideanSpace ℝ (Fin j×Fin 2)
    let e := (hermitianLastCoordinateSplitEquiv j).symm
    let U := crossoverCholeskyFrameCoordinates k
    let V := (ginibreComplexColumnRealificationEquiv (Fin j)).symm
    let D (r : ℝ) := 2*r
    let R (q : X×(ℝ×Z)) : ℝ×(Z×X) := (q.2.1,(q.2.2,q.1))
    let μ := crossoverCholeskyEndpointVolume k
    have hU : Measurable U := measurable_crossoverCholeskyFrameCoordinates k
    have hD : Measurable D := measurable_const.mul measurable_id
    have hV : MeasurePreserving V (volume:Measure E) (volume:Measure Z) :=
      (volume_preserving_ginibreComplexColumnRealificationEquiv (Fin j)).symm
        (ginibreComplexColumnRealificationEquiv (Fin j))
    have hR : MeasurePreserving R volume volume := by
      have hSwap : MeasurePreserving (Prod.swap : X×(ℝ×Z)→(ℝ×Z)×X) volume volume :=
        Measure.measurePreserving_swap
      exact volume_preserving_prodAssoc.comp hSwap
    have hE : MeasurePreserving e volume volume :=
      (volume_preserving_hermitianLastCoordinateSplitEquiv j).symm (hermitianLastCoordinateSplitEquiv j)
    change (μ.prod ((volume:Measure ℝ).prod (volume:Measure E))).map
        (e ∘ R ∘ Prod.map U (Prod.map D V))=_
    rw [← Measure.map_map e.measurable (hR.measurable.comp (hU.prodMap (hD.prodMap hV.measurable))),
      ← Measure.map_map hR.measurable (hU.prodMap (hD.prodMap hV.measurable)),
      ← Measure.map_prod_map _ _ hU (hD.prodMap hV.measurable),
      ← Measure.map_prod_map _ _ hD hV.measurable, hV.map_eq]
    change ((((μ.map U).prod (((volume:Measure ℝ).map D).prod (volume:Measure Z))).map R).map e)=_
    rw [ih, map_volume_crossoverCholeskyFrameCoordinates_double,Measure.prod_smul_left,
      Measure.prod_smul_left,Measure.prod_smul_right,smul_smul, Measure.map_smul _ hR.measurable.aemeasurable]
    change (((2:ℝ≥0∞)⁻¹^(k+1)*2⁻¹) • (volume:Measure (X×(ℝ×Z))).map R).map e=_
    rw [hR.map_eq,Measure.map_smul _ e.measurable.aemeasurable,hE.map_eq]
    exact congrArg (fun c : ℝ≥0∞ ↦ c • (volume:Measure H[j+1])) (pow_succ (2:ℝ≥0∞)⁻¹ (k+1)).symm

theorem map_crossoverCholeskySequentialHaarMeasure_coneEndpointChart (k : ℕ) :
    (crossoverCholeskySequentialHaarMeasure k).map (crossoverConeEndpointChart k)=
      ((2:ℝ≥0∞)⁻¹)^(k+1) • (hermitianConeMeasure (k+1)).map hermitianMatrixOfCoordinates := by
  let C := crossoverConeEndpointChart k
  let F := crossoverCholeskyFrameCoordinates k
  let G := ginibreFrameGramCoordinates (k:=k+1)
  let H := hermitianMatrixOfCoordinates (n:=k+1)
  let w (x : H[k+1]) := ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x))
  have hC : Measurable C := (continuous_crossoverConeEndpointChart k).measurable
  have hF : Measurable F := measurable_crossoverCholeskyFrameCoordinates k
  have hH : Measurable H := (continuous_hermitianMatrixOfCoordinates (k+1)).measurable
  have hw : Measurable w := (Real.continuous_exp.comp continuous_ginibreFrameHaarLogDensity).measurable.ennreal_ofReal
  have hEq (p : Y[k]) : H (G (F p))=C p := by
    change hermitianMatrixOfCoordinates (ginibreFrameGramCoordinates (crossoverCholeskyFrameCoordinates k p))=
      crossoverConeEndpointChart k p
    rw [hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates,
      ginibreFrameTriangular_crossoverCholeskyFrameCoordinates]
    exact (crossoverConeFromCholeskyStateFromEndpoints_eq_gram k p).symm
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (f ∘ H) := hf.comp hH
  have hI : Measurable (fun x ↦ w x*f (H (G x))) := hw.mul (hg.comp measurable_ginibreFrameGramCoordinates)
  rw [lintegral_map hf hC,lintegral_smul_measure,smul_eq_mul,lintegral_map hf hH]
  change (∫⁻ p,(f ∘ C) p ∂crossoverCholeskySequentialHaarMeasure k) =
    ((2:ℝ≥0∞)⁻¹)^(k+1)*(∫⁻ x,(f ∘ H) x ∂hermitianConeMeasure (k+1))
  rw [lintegral_hermitianConeMeasure_eq_ginibreFrameHaar (k+1) hg]
  have hPull := lintegral_map (μ:=crossoverCholeskyEndpointVolume k) hI hF
  rw [map_crossoverCholeskyEndpointVolume_frameCoordinates,lintegral_smul_measure,smul_eq_mul] at hPull
  rw [show (fun x ↦ ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x))*(f ∘ H) (G x)) =
    (fun x ↦ w x*f (H (G x))) from rfl, hPull]
  unfold crossoverCholeskySequentialHaarMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _
    (continuous_crossoverCholeskyEndpointHaarMultiplier k).measurable.ennreal_ofReal (hf.comp hC)]
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k p)*f (C p)=w (F p)*f (H (G (F p)))
  rw [hEq]
  exact congrArg (fun a : ℝ ↦ ENNReal.ofReal a * f (C p))
    (crossoverCholeskyFrameCoordinates_haarMultiplier k p).symm

theorem crossoverConeInvariantVolume_eq_hermitianConeMeasure (k : ℕ) :
    crossoverConeInvariantVolume k=
      (2:ℝ≥0∞)^ginibreTriangularDimension (k+1) • (hermitianConeMeasure (k+1)).map
        hermitianMatrixOfCoordinates := by
  unfold crossoverConeInvariantVolume
  rw [map_crossoverCholeskySequentialHaarMeasure_coneEndpointChart,smul_smul]
  congr 1
  rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2), pow_add, ← ENNReal.inv_pow]
  have hTwo : ENNReal.ofReal (2:ℝ)=(2:ℝ≥0∞) := by norm_num
  rw [hTwo,mul_right_comm,ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]

end NHBandPoisson
