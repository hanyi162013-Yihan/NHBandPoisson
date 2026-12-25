module

public import NHBandPoisson.CrossoverFreeCholeskyJointTangentRow
public import NHBandPoisson.CrossoverConeEndpointChart
public import NHBandPoisson.CrossoverCholeskyDriverStart
public import NHBandPoisson.CrossoverCholeskyDiagonalBridgeProjection

/-! Simultaneously keep the free state and its terminal log and
shear coordinates divided by the square root of the time. This
family has a weakly continuous extension to time zero. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "Z[" k "]" => X[k+1]×Y[k]
local notation "I[" k "]" => ℝ×(Z[k]×P)

def crossoverFreeCholeskyTangentCoordinateStep (k : ℕ) (p : I[k]) : ProbabilityMeasure Z[k+1] :=
  let s := Real.sqrt p.1
  let x := p.2.1.1
  let y := p.2.1.2
  let b := p.2.2
  (crossoverFreeCholeskyShearFiber (k+1) zero_lt_one (x,s • b)).map
    (fun z ↦ (crossoverQuadraticStateExtend (k+1) ((x,s • b),s • z),(y,(b 1,z 1))))

theorem continuous_crossoverFreeCholeskyTangentCoordinateStep (k : ℕ) :
    Continuous (crossoverFreeCholeskyTangentCoordinateStep k) := by
  let F (p : I[k]×V[k+1]) :=
    (crossoverQuadraticStateExtend (k+1) ((p.1.2.1.1,Real.sqrt p.1.1 • p.1.2.2),Real.sqrt p.1.1 • p.2),
      (p.1.2.1.2,(p.1.2.2 1,p.2 1)))
  have hS : Continuous (fun p : I[k]×V[k+1] ↦ Real.sqrt p.1.1) := Real.continuous_sqrt.comp continuous_fst.fst
  have hF : Continuous F := ((continuous_crossoverQuadraticStateExtend (k+1)).comp
    ((continuous_fst.snd.fst.fst.prodMk (hS.smul continuous_fst.snd.snd)).prodMk
      (hS.smul continuous_snd))).prodMk
        (continuous_fst.snd.fst.snd.prodMk (((continuous_eval_const (1:unitInterval)).comp continuous_fst.snd.snd).prodMk
          ((continuous_eval_const (1:unitInterval)).comp continuous_snd)))
  have hA : Continuous (fun p : I[k] ↦ (p.2.1.1,Real.sqrt p.1 • p.2.2)) :=
    continuous_snd.fst.fst.prodMk ((Real.continuous_sqrt.comp continuous_fst).smul continuous_snd.snd)
  exact (continuous_probabilityMeasure_map_family hF).comp
    (continuous_id.prodMk ((continuous_crossoverFreeCholeskyShearFiber (k+1) zero_lt_one).comp hA))

def crossoverFreeCholeskyTangentCoordinates (v : ℕ→ℝ) : (k : ℕ)→ℝ→ProbabilityMeasure Z[k]
  | 0 => fun t ↦ (crossoverCholeskyNormalizedDiagonalFamily (v 0) t).map
      (fun b ↦ ((crossoverRankOneLogVector (Real.sqrt t • b),
        crossoverRankOnePositivePath (Real.sqrt t • b)),b 1))
  | k+1 => fun t ↦ probabilityMeasureComposeKernel
      (probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyTangentCoordinateStep k))
      ((diracProba t).prod ((crossoverFreeCholeskyTangentCoordinates v k t).prod
        (crossoverCholeskyNormalizedDiagonalFamily (v (k+1)) t)))

theorem continuous_crossoverFreeCholeskyTangentCoordinates (v : ℕ→ℝ) (k : ℕ) :
    Continuous (crossoverFreeCholeskyTangentCoordinates v k) := by
  induction k with
  | zero =>
    let F (p : ℝ×P) := ((crossoverRankOneLogVector (Real.sqrt p.1 • p.2),
      crossoverRankOnePositivePath (Real.sqrt p.1 • p.2)),p.2 1)
    have hS : Continuous (fun p : ℝ×P ↦ Real.sqrt p.1 • p.2) :=
      (Real.continuous_sqrt.comp continuous_fst).smul continuous_snd
    have hF : Continuous F := ((continuous_crossoverRankOneLogVector.prodMk
      continuous_crossoverRankOnePositivePath).comp hS).prodMk
        ((continuous_eval_const (1:unitInterval)).comp continuous_snd)
    exact (continuous_probabilityMeasure_map_family hF).comp
      (continuous_id.prodMk (continuous_crossoverCholeskyNormalizedDiagonalFamily (v 0)))
  | succ k ih =>
    have hProd := ProbabilityMeasure.continuous_prod.comp
      (ih.prodMk (continuous_crossoverCholeskyNormalizedDiagonalFamily (v (k+1))))
    exact (continuous_probabilityMeasureComposeKernel_of_continuous _
      (continuous_crossoverFreeCholeskyTangentCoordinateStep k)).comp
        (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk hProd))

theorem continuous_crossoverFreeCholeskyNormalizedTerminalLaw (v : ℕ→ℝ) (k : ℕ) :
    Continuous (fun t ↦ (crossoverFreeCholeskyTangentCoordinates v k t).map Prod.snd) :=
  (ProbabilityMeasure.continuous_map continuous_snd).comp (continuous_crossoverFreeCholeskyTangentCoordinates v k)

def crossoverCholeskyEndpointScale (s : ℝ) : (k : ℕ)→Y[k]→Y[k]
  | 0 => fun y ↦ s*y
  | k+1 => fun p ↦ (crossoverCholeskyEndpointScale s k p.1,(s*p.2.1,s • p.2.2))

theorem continuous_crossoverCholeskyEndpointScale (s : ℝ) (k : ℕ) :
    Continuous (crossoverCholeskyEndpointScale s k) := by
  induction k with
  | zero => exact continuous_const.mul continuous_id
  | succ k ih =>
    exact (ih.comp continuous_fst).prodMk
      ((continuous_const.mul continuous_snd.fst).prodMk (continuous_snd.snd.const_smul s))

private theorem crossoverCholeskyTerminalState_extend (k : ℕ) (x : X[k]) (b : P) (z : V[k]) :
    crossoverCholeskyTerminalState (k+1) (crossoverQuadraticStateExtend k ((x,b),z))=
      crossoverCholeskyTerminalStateExtend k (crossoverCholeskyTerminalState k x) (b 1) (z 1) := rfl

private theorem measurableSet_crossoverFreeCholeskyTangentCoordinates_terminal
    (s : ℝ) (k : ℕ) : MeasurableSet {p : Z[k] | crossoverCholeskyTerminalState (k+1) p.1=
      crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p.2)} :=
  (isClosed_eq ((continuous_crossoverCholeskyTerminalState (k+1)).comp continuous_fst)
    ((continuous_crossoverCholeskyStateFromEndpoints k).comp
      ((continuous_crossoverCholeskyEndpointScale s k).comp continuous_snd))).measurableSet

theorem ae_crossoverFreeCholeskyTangentCoordinates_terminal (v : ℕ→ℝ) (k : ℕ) (t : ℝ) :
    ∀ᵐ p ∂(crossoverFreeCholeskyTangentCoordinates v k t:Measure Z[k]),
      crossoverCholeskyTerminalState (k+1) p.1=
        crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale (Real.sqrt t) k p.2) := by
  let s := Real.sqrt t
  induction k with
  | zero =>
    let F (b : P) := ((crossoverRankOneLogVector (s • b),crossoverRankOnePositivePath (s • b)),b 1)
    have hScale : Continuous (fun b : P ↦ s • b) := continuous_id.const_smul s
    have hF : Measurable F := (((continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).comp
      hScale).prodMk (continuous_eval_const (1:unitInterval))).measurable
    change ∀ᵐ p ∂((crossoverCholeskyNormalizedDiagonalFamily (v 0) t).map F:Measure Z[0]),_
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hF.aemeasurable (measurableSet_crossoverFreeCholeskyTangentCoordinates_terminal s 0)).mpr
    exact ae_of_all _ fun _ ↦ rfl
  | succ k ih =>
    let K := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyTangentCoordinateStep k)
    let Q := crossoverFreeCholeskyTangentCoordinates v k t
    let D := crossoverCholeskyNormalizedDiagonalFamily (v (k+1)) t
    let μ := ((diracProba t).prod (Q.prod D):Measure I[k])
    let S := {p : Z[k+1] | crossoverCholeskyTerminalState (k+2) p.1=
      crossoverCholeskyStateFromEndpoints (k+1) (crossoverCholeskyEndpointScale s (k+1) p.2)}
    have hS : MeasurableSet S := measurableSet_crossoverFreeCholeskyTangentCoordinates_terminal s (k+1)
    have hInput : ∀ᵐ p ∂μ,p.1=t ∧ crossoverCholeskyTerminalState (k+1) p.2.1.1=
      crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p.2.1.2) := by
      have hM := measurableSet_crossoverFreeCholeskyTangentCoordinates_terminal s k
      unfold μ
      rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod]
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_const).inter
        ((measurable_fst.comp measurable_snd) hM))).mpr
      filter_upwards [show ∀ᵐ x ∂(diracProba t:Measure ℝ),x=t by
        change ∀ᵐ x ∂Measure.dirac t,x=t
        rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr rfl] with u hu
      have hConst : MeasurableSet {p : Z[k]×P | u=t} := measurableSet_eq_fun measurable_const measurable_const
      apply (Measure.ae_prod_iff_ae_ae (hConst.inter (measurable_fst hM))).mpr
      exact ih.mono fun _ hp ↦ ae_of_all _ fun _ ↦ ⟨hu,hp⟩
    change ∀ᵐ p ∂μ.bind K,p∈S
    apply ae_iff.mpr
    change μ.bind K Sᶜ=0
    rw [Measure.bind_apply hS.compl K.measurable.aemeasurable]
    apply (lintegral_eq_zero_iff' ((Measure.measurable_coe hS.compl).comp K.measurable).aemeasurable).mpr
    filter_upwards [hInput] with ⟨u,⟨x,y⟩,b⟩ h
    obtain ⟨rfl,hxy⟩ := h
    let F (z : V[k+1]) :=
      (crossoverQuadraticStateExtend (k+1) ((x,s • b),s • z),(y,(b 1,z 1)))
    have hF : Measurable F := by
      apply Measurable.prodMk
      · exact (continuous_crossoverQuadraticStateExtend (k+1)).measurable.comp
          (measurable_const.prodMk ((continuous_id.const_smul s : Continuous (fun z : V[k+1] ↦ s • z)).measurable))
      · exact measurable_const.prodMk (measurable_const.prodMk (continuous_eval_const (1:unitInterval)).measurable)
    change ((crossoverFreeCholeskyShearFiber (k+1) zero_lt_one (x,s • b)).map F:Measure Z[k+1]) Sᶜ=0
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hF hS.compl]
    have hEmpty : F ⁻¹' Sᶜ=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      apply hz
      change crossoverCholeskyTerminalState (k+2) (crossoverQuadraticStateExtend (k+1) ((x,s • b),s • z))=
        crossoverCholeskyStateFromEndpoints (k+1) (crossoverCholeskyEndpointScale s (k+1) (y,(b 1,z 1)))
      rw [crossoverCholeskyTerminalState_extend,hxy]
      rfl
    rw [hEmpty,measure_empty]

theorem crossoverFreeCholeskyTangentCoordinates_map_state {t : ℝ} (ht : 0<t) (v : ℕ→ℝ) (k : ℕ) :
    (crossoverFreeCholeskyTangentCoordinates v k t).map Prod.fst=crossoverFreeCholeskyState ht v k := by
  let s := Real.sqrt t
  induction k with
  | zero =>
    let R (b : P) := (crossoverRankOneLogVector b,crossoverRankOnePositivePath b)
    let H (b : P) := (R (s • b),b 1)
    let D := crossoverCholeskyNormalizedDiagonalFamily (v 0) t
    have hR : Measurable R := (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    have hS : Measurable (fun b : P ↦ s • b) := (continuous_id.const_smul s).measurable
    have hH : Measurable H := (hR.comp hS).prodMk (continuous_eval_const (1:unitInterval)).measurable
    change (D.map H).map Prod.fst=(crossoverCholeskyDiagonalFreePathLaw t (v 0)).map R
    rw [← crossoverCholeskyNormalizedDiagonalFamily_rescaled ht]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst hH,Measure.map_map hR hS]
    rfl
  | succ k ih =>
    let j := k+1
    let K := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyTangentCoordinateStep k)
    let Q := crossoverFreeCholeskyTangentCoordinates v k t
    let D := crossoverCholeskyNormalizedDiagonalFamily (v j) t
    let μ := ((diracProba t).prod (Q.prod D):Measure I[k])
    let L := crossoverFreeCholeskyRowKernel j ht
    let F (p : I[k]) := (p.2.1.1,s • p.2.2)
    have hS : Measurable (fun b : P ↦ s • b) := (continuous_id.const_smul s).measurable
    have hF : Measurable F := measurable_snd.fst.fst.prodMk (hS.comp measurable_snd.snd)
    have hD : (D:Measure P).map (fun b ↦ s • b)=(crossoverCholeskyDiagonalFreePathLaw t (v j):Measure P) := by
      simpa only [ProbabilityMeasure.toMeasure_map] using congrArg (fun p : ProbabilityMeasure P ↦ (p:Measure P))
        (crossoverCholeskyNormalizedDiagonalFamily_rescaled ht (v j))
    have hQ : (Q:Measure Z[k]).map Prod.fst=(crossoverFreeCholeskyState ht v k:Measure X[j]) := by
      simpa only [ProbabilityMeasure.toMeasure_map] using congrArg (fun p : ProbabilityMeasure X[j] ↦ (p:Measure X[j])) ih
    have hInput : μ.map F=((crossoverFreeCholeskyState ht v k).prod (crossoverCholeskyDiagonalFreePathLaw t (v j)):Measure (X[j]×P)) := by
      unfold μ
      rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod]
      change ((Measure.dirac t).prod ((Q:Measure Z[k]).prod (D:Measure P))).map F=_
      have hPair : Measurable (Prod.mk t : Z[k]×P→I[k]) := measurable_const.prodMk measurable_id
      rw [Measure.dirac_prod,Measure.map_map hF hPair]
      change ((Q:Measure Z[k]).prod (D:Measure P)).map (Prod.map Prod.fst (fun b ↦ s • b))=_
      rw [← Measure.map_prod_map _ _ measurable_fst hS,hQ,hD]
    have hRows : (fun p ↦ (K p).map Prod.fst)=ᵐ[μ] (L ∘ F) := by
      have ha : ∀ᵐ p ∂μ,p.1=t := by
        unfold μ
        rw [ProbabilityMeasure.toMeasure_prod]
        change ∀ᵐ p ∂(Measure.dirac t).prod (Q.prod D:Measure (Z[k]×P)),p.1=t
        rw [Measure.dirac_prod]
        apply (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
          (measurableSet_eq_fun measurable_fst measurable_const)).mpr
        exact ae_of_all _ fun _ ↦ rfl
      filter_upwards [ha] with ⟨u,⟨x,y⟩,b⟩ hu
      have hEq : u=t := hu
      subst u
      let A (z : V[j]) := (crossoverQuadraticStateExtend j ((x,s • b),s • z),(y,(b 1,z 1)))
      let B (z : V[j]) := crossoverQuadraticStateExtend j ((x,s • b),z)
      have hB : Measurable B := (continuous_crossoverQuadraticStateExtend j).measurable.comp
        (measurable_const.prodMk measurable_id)
      have hScale : Measurable (fun z : V[j] ↦ s • z) := (continuous_id.const_smul s).measurable
      have hA : Measurable A := (hB.comp hScale).prodMk
        (measurable_const.prodMk (measurable_const.prodMk (continuous_eval_const (1:unitInterval)).measurable))
      change ((crossoverFreeCholeskyShearFiber j zero_lt_one (x,s • b)).map A:Measure Z[j]).map Prod.fst=L (x,s • b)
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst hA,
        crossoverFreeCholeskyRowKernel_apply,crossoverFreeCholeskyShearFiber_timeScale j ht,
        ProbabilityMeasure.toMeasure_map,Measure.map_map hB hScale]
      rfl
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (μ.bind K).map Prod.fst=(crossoverFreeCholeskyRankStep j ht (v j) (crossoverFreeCholeskyState ht v k):Measure X[j+1])
    rw [crossoverFreeCholeskyRankStep_eq_rowKernel,Measure.map_bind K.measurable.aemeasurable measurable_fst.aemeasurable,
      Measure.bind_congr_right hRows]
    change μ.bind (fun p ↦ L (F p))=_
    rw [← Measure.bind_map hF.aemeasurable L.measurable.aemeasurable,hInput]

def crossoverCholeskyFlatTerminalTangentLaw : (k : ℕ)→ProbabilityMeasure Y[k]
  | 0 => crossoverCholeskyDiagonalEndpointLaw 1 0
  | k+1 => (crossoverCholeskyFlatTerminalTangentLaw k).prod
      ((crossoverCholeskyDiagonalEndpointLaw 1 0).prod
        (zeroMeanMultivariateGaussianLaw ((1/2:ℝ) • (1:Matrix (Fin (k+1)×Fin 2) (Fin (k+1)×Fin 2) ℝ))))

private theorem crossoverCholeskyNormalizedDiagonalFamily_zero_terminal (v : ℝ) :
    (crossoverCholeskyNormalizedDiagonalFamily v 0).map (fun b : P ↦ b 1)=
      crossoverCholeskyDiagonalEndpointLaw 1 0 := by
  rw [crossoverCholeskyNormalizedDiagonalFamily_zero]
  have h := congrArg (Measure.map Prod.snd) (map_crossoverCholeskyDiagonalFreePathLaw_bridge_endpoint
    (T:=1) (by norm_num) 0)
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd
    (continuous_unitIntervalBridge.measurable.prodMk (continuous_eval_const (1:unitInterval)).measurable),
    Function.comp_def,Measure.map_snd_prod,measure_univ,one_smul] using h

theorem crossoverFreeCholeskyTangentCoordinates_zero (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyTangentCoordinates v k 0=
      (diracProba (crossoverCholeskyIdentityPath (k+1))).prod (crossoverCholeskyFlatTerminalTangentLaw k) := by
  induction k with
  | zero =>
    let x := crossoverCholeskyIdentityPath 1
    let D := crossoverCholeskyNormalizedDiagonalFamily (v 0) 0
    have hD : (D:Measure P).map (fun b ↦ b 1)=(crossoverCholeskyDiagonalEndpointLaw 1 0:Measure ℝ) := by
      simpa only [ProbabilityMeasure.toMeasure_map] using congrArg (fun r : ProbabilityMeasure ℝ ↦ (r:Measure ℝ))
        (crossoverCholeskyNormalizedDiagonalFamily_zero_terminal (v 0))
    have hX : (crossoverRankOneLogVector (0:P),crossoverRankOnePositivePath 0)=x := by
      apply Prod.ext
      · rfl
      · ext t i j
        have h : i=j := Subsingleton.elim _ _
        subst j
        change (Real.exp 0:ℂ)=(1:M[1]) i i
        simp
    apply ProbabilityMeasure.toMeasure_injective
    simp only [crossoverFreeCholeskyTangentCoordinates,crossoverCholeskyFlatTerminalTangentLaw,
      ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Real.sqrt_zero,zero_smul,hX]
    change (D:Measure P).map (fun b ↦ (x,b 1))=(Measure.dirac x).prod (crossoverCholeskyDiagonalEndpointLaw 1 0:Measure ℝ)
    have hPair : Measurable (Prod.mk x : ℝ→Z[0]) := measurable_const.prodMk measurable_id
    rw [← hD,Measure.dirac_prod,Measure.map_map hPair
      (continuous_eval_const (1:unitInterval)).measurable]
    rfl
  | succ k ih =>
    let j := k+1
    let x := crossoverCholeskyIdentityPath j
    let y := crossoverCholeskyIdentityPath (j+1)
    let F (p : Y[k]×P) : I[k] := (0,((x,p.1),p.2))
    let H (p : (Y[k]×P)×V[j]) : Z[j] := (y,(p.1.1,(p.1.2 1,p.2 1)))
    let K := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyTangentCoordinateStep k)
    let D := crossoverCholeskyNormalizedDiagonalFamily (v j) 0
    let Q := crossoverCholeskyFlatTerminalTangentLaw k
    let W := crossoverFreeCholeskyShearFiber j zero_lt_one (x,0)
    let μ := (((diracProba (0:ℝ)).prod (((diracProba x).prod Q).prod D)):Measure I[k])
    let ρ := (Q:Measure Y[k]).prod (D:Measure P)
    let ω := (W:Measure V[j])
    have hF : Measurable F := measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hEvalP : Measurable (fun f : P ↦ f 1) := (continuous_eval_const (1:unitInterval)).measurable
    have hEvalV : Measurable (fun f : V[j] ↦ f 1) := (continuous_eval_const (1:unitInterval)).measurable
    have hH : Measurable H := measurable_const.prodMk (measurable_fst.fst.prodMk
      ((hEvalP.comp measurable_fst.snd).prodMk (hEvalV.comp measurable_snd)))
    have hμ : μ=ρ.map F := by
      unfold μ
      simp only [ProbabilityMeasure.toMeasure_prod]
      change (Measure.dirac (0:ℝ)).prod (((Measure.dirac x).prod (Q:Measure Y[k])).prod (D:Measure P))=_
      have hPair : Measurable (Prod.mk x : Y[k]→Z[k]) := measurable_const.prodMk measurable_id
      have hOuter : Measurable (Prod.mk (0:ℝ) : Z[k]×P→I[k]) := measurable_const.prodMk measurable_id
      have hProd : ((Measure.dirac x).prod (Q:Measure Y[k])).prod (D:Measure P)=
          ρ.map (Prod.map (Prod.mk x) id) := by
        unfold ρ
        rw [Measure.dirac_prod,← Measure.map_prod_map _ _ hPair measurable_id,Measure.map_id]
      rw [Measure.dirac_prod,hProd,Measure.map_map hOuter (hPair.prodMap measurable_id)]
      rfl
    have hK : (K ∘ F)=fun p ↦ ω.map (fun z ↦ H (p,z)) := by
      funext p
      change ((crossoverFreeCholeskyTangentCoordinateStep k (F p)):Measure Z[j])=_
      unfold crossoverFreeCholeskyTangentCoordinateStep F H ω W
      simp only [ProbabilityMeasure.toMeasure_map,Real.sqrt_zero,zero_smul]
      congr 1
      funext z
      have hz : (0:ℝ) • z=(0:V[j]) := zero_smul ℝ z
      rw [hz]
      exact congrArg (fun r : X[j+1] ↦ (r,(p.1,(p.2 1,z 1)))) (crossoverCholeskyIdentityPath_extend j)
    have hBind : ρ.bind (fun p ↦ ω.map (fun z ↦ H (p,z)))=(ρ.prod ω).map H := by
      ext A hA
      rw [Measure.map_apply hH hA,Measure.prod_apply (hH hA),Measure.bind_apply hA]
      · exact lintegral_congr fun p ↦ Measure.map_apply (hH.comp (measurable_const.prodMk measurable_id)) hA
      · exact hK ▸ (K.measurable.comp hF).aemeasurable
    have hD : (D:Measure P).map (fun b ↦ b 1)=(crossoverCholeskyDiagonalEndpointLaw 1 0:Measure ℝ) := by
      simpa only [ProbabilityMeasure.toMeasure_map] using congrArg (fun r : ProbabilityMeasure ℝ ↦ (r:Measure ℝ))
        (crossoverCholeskyNormalizedDiagonalFamily_zero_terminal (v j))
    let Γ := zeroMeanMultivariateGaussianLaw ((1/2:ℝ) • (1:Matrix (Fin j×Fin 2) (Fin j×Fin 2) ℝ))
    have hW : ω.map (fun z ↦ z 1)=(Γ:Measure E[j]) := by
      have h := map_crossoverFreeCholeskyTangentShearLaw_zero v k
      rw [crossoverFreeCholeskyTangentShearLaw_zero] at h
      simpa only [ProbabilityMeasure.toMeasure_map] using congrArg (fun r : ProbabilityMeasure E[j] ↦ (r:Measure E[j])) h
    apply ProbabilityMeasure.toMeasure_injective
    unfold crossoverFreeCholeskyTangentCoordinates
    rw [ih]
    change μ.bind K=((diracProba y).prod (crossoverCholeskyFlatTerminalTangentLaw (k+1)):Measure Z[j])
    rw [hμ,Measure.bind_map hF.aemeasurable K.measurable.aemeasurable]
    change ρ.bind (K ∘ F)=_
    rw [hK,hBind]
    simp only [crossoverCholeskyFlatTerminalTangentLaw,ProbabilityMeasure.toMeasure_prod]
    change (ρ.prod ω).map H=(Measure.dirac y).prod ((Q:Measure Y[k]).prod
      ((crossoverCholeskyDiagonalEndpointLaw 1 0:Measure ℝ).prod (Γ:Measure E[j])))
    let L (p : Y[k]×P×V[j]) := (p.1,(p.2.1 1,p.2.2 1))
    let A : (Y[k]×P)×V[j] ≃ᵐ Y[k]×P×V[j] := MeasurableEquiv.prodAssoc
    have hL : Measurable L := measurable_id.prodMap (hEvalP.prodMap hEvalV)
    rw [Measure.dirac_prod,← hD,← hW,Measure.map_prod_map _ _ hEvalP hEvalV,
      ← Measure.map_id (μ:=(Q:Measure Y[k]))]
    rw [Measure.map_prod_map _ _ measurable_id (hEvalP.prodMap hEvalV)]
    have hPair : Measurable (Prod.mk y : Y[j]→Z[j]) := measurable_const.prodMk measurable_id
    change _=(((Q:Measure Y[k]).prod ((D:Measure P).prod ω)).map L).map (Prod.mk y)
    rw [Measure.map_map hPair hL,
      ← (measurePreserving_prodAssoc (Q:Measure Y[k]) (D:Measure P) ω).map_eq,
      Measure.map_map (hPair.comp hL) A.measurable]
    rfl

theorem tendsto_crossoverFreeCholeskyNormalizedTerminalLaw_zero (v : ℕ→ℝ) (k : ℕ) :
    Tendsto (fun t ↦ (crossoverFreeCholeskyTangentCoordinates v k t).map Prod.snd)
      (𝓝[>] 0) (𝓝 (crossoverCholeskyFlatTerminalTangentLaw k)) := by
  have h := (continuous_crossoverFreeCholeskyNormalizedTerminalLaw v k).continuousAt.continuousWithinAt
    (s:=Set.Ioi (0:ℝ)) (x:=0)
  have h₀ : (crossoverFreeCholeskyTangentCoordinates v k 0).map Prod.snd=crossoverCholeskyFlatTerminalTangentLaw k := by
    rw [crossoverFreeCholeskyTangentCoordinates_zero]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.map_snd_prod,measure_univ,one_smul]
  change Tendsto _ _ (𝓝 ((crossoverFreeCholeskyTangentCoordinates v k 0).map Prod.snd)) at h
  simpa only [h₀] using h

end NHBandPoisson
