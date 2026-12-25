module

public import NHBandPoisson.CrossoverBrownianShearFiniteIncrements
public import NHBandPoisson.CrossoverBrownianShearPathIndependence
public import NHBandPoisson.CrossoverBrownianShearIntervalLaw
public import NHBandPoisson.CrossoverCholeskyDriverStart
public import NHBandPoisson.UnitDyadicPathLaw

/-! An affine restriction of a deterministic weighted shear has
the law of the shear run at the corresponding shorter time, with
the weight read along the restricted interval. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology Matrix.Norms.Elementwise Interval

namespace NHBandPoisson

local notation "U[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])

def crossoverAffineTime (a b : unitInterval) (hab : a≤b) : C(unitInterval,unitInterval) :=
  ⟨fun u ↦ ⟨((b:ℝ)-(a:ℝ))*(u:ℝ)+(a:ℝ),by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hab) u.2.1) a.2.1
    · have h := mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.mpr hab)
      linarith [b.2.2]⟩,
    Continuous.subtype_mk ((continuous_subtype_val.const_mul _).add_const _) _⟩

theorem monotone_crossoverAffineTime (a b : unitInterval) (hab : a≤b) :
    Monotone (crossoverAffineTime a b hab) := by
  intro u v huv
  change ((b:ℝ)-(a:ℝ))*(u:ℝ)+(a:ℝ)≤((b:ℝ)-(a:ℝ))*(v:ℝ)+(a:ℝ)
  exact add_le_add (mul_le_mul_of_nonneg_left (show (u:ℝ)≤(v:ℝ) from huv) (sub_nonneg.mpr hab)) le_rfl

@[simp] theorem crossoverAffineTime_zero (a b : unitInterval) (hab : a≤b) :
    crossoverAffineTime a b hab 0=a := by apply Subtype.ext; simp [crossoverAffineTime]

@[simp] theorem crossoverAffineTime_one (a b : unitInterval) (hab : a≤b) :
    crossoverAffineTime a b hab 1=b := by apply Subtype.ext; simp [crossoverAffineTime]

theorem crossoverBrownianShearIntervalGram_affine (k : ℕ) (w : unitInterval→M[k])
    (a b : unitInterval) (hab : a≤b) (s t : unitInterval) :
    ((b:ℝ)-(a:ℝ)) • crossoverBrownianShearIntervalGram k (w ∘ crossoverAffineTime a b hab) s t=
      crossoverBrownianShearIntervalGram k w (crossoverAffineTime a b hab s) (crossoverAffineTime a b hab t) := by
  let c := (b:ℝ)-(a:ℝ)
  ext i j
  let f (x : ℝ) := gaussianComplexMatrixRealification ((w (projIcc 0 1 zero_le_one x))ᴴ*
    w (projIcc 0 1 zero_le_one x)) i j
  simp only [crossoverBrownianShearIntervalGram,Matrix.smul_apply,Matrix.of_apply,Function.comp_apply]
  change _ = ∫ x in c*(s:ℝ)+(a:ℝ)..c*(t:ℝ)+(a:ℝ),f x
  rw [← intervalIntegral.smul_integral_comp_mul_add f c (a:ℝ)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hmem : x∈Icc (0:ℝ) 1 := (uIcc_subset_Icc s.2 t.2) hx
  let y : unitInterval := ⟨x,hmem⟩
  have hy : projIcc 0 1 zero_le_one x=y := projIcc_of_mem _ hmem
  have hφ : projIcc 0 1 zero_le_one (c*x+(a:ℝ))=crossoverAffineTime a b hab y := by
    have hmem' : c*x+(a:ℝ)∈Icc (0:ℝ) 1 := (crossoverAffineTime a b hab y).2
    exact projIcc_of_mem _ hmem'
  unfold f
  dsimp only
  rw [hy,hφ]

private theorem probabilityMeasure_eq_of_ae_start_zero_and_dyadic_increments
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
    {P Q : ProbabilityMeasure C(unitInterval,E)} (hP : ∀ᵐ f ∂(P:Measure C(unitInterval,E)),f 0=0)
    (hQ : ∀ᵐ f ∂(Q:Measure C(unitInterval,E)),f 0=0)
    (h : ∀ m : ℕ, P.map (fun (f : C(unitInterval,E)) (i : Fin (2^m)) ↦
        f (unitDyadicGrid m i.succ)-f (unitDyadicGrid m i.castSucc))=
      Q.map (fun (f : C(unitInterval,E)) (i : Fin (2^m)) ↦
        f (unitDyadicGrid m i.succ)-f (unitDyadicGrid m i.castSucc))) : P=Q := by
  apply probabilityMeasure_eq_of_unitDyadicEval
  intro m
  let J := Fin (2^m+1)
  let I := Fin (2^m)
  let F (v : J→E) := (v 0,fun i : I ↦ v i.succ-v i.castSucc)
  let L := unitDyadicEval (E:=E) m
  let G (f : C(unitInterval,E)) (i : I) := f (unitDyadicGrid m i.succ)-f (unitDyadicGrid m i.castSucc)
  let H (v : I→E) := ((0:E),v)
  have hF : Continuous F := (continuous_apply 0).prodMk
    (continuous_pi fun i ↦ (continuous_apply i.succ).sub (continuous_apply i.castSucc))
  have hInj : Function.Injective F := by
    intro x y hxy
    have hδ := congrArg Prod.snd hxy
    funext i
    induction i using Fin.induction with
    | zero => exact congrArg Prod.fst hxy
    | succ i hi =>
      have hstep := congrFun hδ i
      change x i.succ-x i.castSucc=y i.succ-y i.castSucc at hstep
      rw [hi] at hstep
      simpa only [sub_add_cancel] using congrArg (fun z ↦ z+y i.castSucc) hstep
  have hE := hF.measurableEmbedding hInj
  have hL := (continuous_unitDyadicEval (E:=E) m).measurable
  have hG : Measurable G := measurable_pi_iff.mpr fun i ↦
    ((continuous_eval_const _).sub (continuous_eval_const _)).measurable
  have hH : Measurable H := measurable_const.prodMk measurable_id
  have hMap (R : ProbabilityMeasure C(unitInterval,E)) (hR : ∀ᵐ f ∂(R:Measure C(unitInterval,E)),f 0=0) :
      ((R:Measure C(unitInterval,E)).map L).map F=((R:Measure C(unitInterval,E)).map G).map H := by
    rw [Measure.map_map hF.measurable hL,Measure.map_map hH hG]
    apply Measure.map_congr
    filter_upwards [hR] with f hf
    simp [F,G,H,unitDyadicEval,hf]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  apply hE.map_injective
  rw [hMap P hP,hMap Q hQ]
  congr 1
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg (fun r : ProbabilityMeasure (I→E) ↦ (r:Measure (I→E))) (h m)

theorem crossoverBrownianShearFiber_affine_restriction (k : ℕ) {T : ℝ} (hT : 0≤T)
    (w : unitInterval→M[k]) (hw : Continuous w) (a b : unitInterval) (hab : a≤b)
    {P Q : ProbabilityMeasure V[k]}
    (hP : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    (hQ : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m (T*((b:ℝ)-(a:ℝ)))
      (w ∘ crossoverAffineTime a b hab)) atTop (𝓝 Q)) :
    P.map (crossoverRebasedIntervalPath a (crossoverAffineTime a b hab))=Q := by
  let E := EuclideanSpace ℝ U[k]
  let φ := crossoverAffineTime a b hab
  let F : V[k] →L[ℝ] V[k] := crossoverRebasedIntervalPath a φ
  let c := (b:ℝ)-(a:ℝ)
  have hc : 0≤c := sub_nonneg.mpr hab
  have hF : Measurable F := F.continuous.measurable
  apply probabilityMeasure_eq_of_ae_start_zero_and_dyadic_increments
  · have hS : MeasurableSet {f : V[k] | f 0=0} :=
      (isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).measurableSet
    change ∀ᵐ f ∂((P.map F):Measure V[k]),f 0=0
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hF.aemeasurable hS).mpr
    exact ae_of_all _ fun f ↦ by
      change f (φ 0)-f a=0
      simp [φ]
  · have hZero := map_crossoverBrownianShearFiber_eval_zero k (T*c) (w ∘ φ) hQ
    let Z (f : V[k]) := f 0
    have hZ : Measurable Z := (continuous_eval_const (0:unitInterval)).measurable
    have hMap : (Q:Measure V[k]).map Z=Measure.dirac (0:E) := by
      change (Q:Measure V[k]).map (fun f : V[k] ↦ f 0)=(diracProba (0:E):Measure E)
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg (fun r : ProbabilityMeasure E ↦ (r:Measure E)) hZero
    apply (ae_map_iff hZ.aemeasurable isClosed_singleton.measurableSet).mp
    rw [hMap,ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  · intro m
    let I := Fin (2^m)
    let s (i : I) := unitDyadicGrid m i.castSucc
    let t (i : I) := unitDyadicGrid m i.succ
    let G (f : V[k]) (i : I) := f (t i)-f (s i)
    let H (f : V[k]) (i : I) := f (φ (t i))-f (φ (s i))
    have hG (i : I) : Continuous (fun f ↦ G f i) := (continuous_eval_const _).sub (continuous_eval_const _)
    have hH (i : I) : Continuous (fun f ↦ H f i) := (continuous_eval_const _).sub (continuous_eval_const _)
    have hGF : Measurable G := (continuous_pi hG).measurable
    have hSect : G ∘ F=H := by
      funext f i
      change f (φ (t i))-f a-(f (φ (s i))-f a)=_
      unfold H
      abel
    have hst (i : I) : s i≤t i := monotone_unitDyadicGrid m (Nat.le_succ i.val)
    have hDis : Pairwise (fun i j ↦ t i≤s j∨t j≤s i) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hij | hij
      · exact Or.inl (monotone_unitDyadicGrid m (show i.succ ≤ j.castSucc from hij))
      · exact Or.inr (monotone_unitDyadicGrid m (show j.succ ≤ i.castSucc from hij))
    have hIndP := iIndepFun_crossoverBrownianShearFiber_disjoint_increments k hT w hP
      (φ ∘ s) (φ ∘ t) (fun i ↦ monotone_crossoverAffineTime a b hab (hst i))
      (fun i j hij ↦ (hDis hij).imp (fun h ↦ monotone_crossoverAffineTime a b hab h)
        (fun h ↦ monotone_crossoverAffineTime a b hab h))
    have hIndQ := iIndepFun_crossoverBrownianShearFiber_disjoint_increments k (mul_nonneg hT hc)
      (w ∘ φ) hQ s t hst hDis
    have hMarginal (i : I) : P.map (fun f ↦ H f i)=Q.map (fun f ↦ G f i) := by
      rw [map_crossoverBrownianShearFiber_increment k hT w hw hP
        (monotone_crossoverAffineTime a b hab (hst i)),
        map_crossoverBrownianShearFiber_increment k (mul_nonneg hT hc) (w ∘ φ) (hw.comp φ.continuous)
          hQ (hst i),← smul_smul,crossoverBrownianShearIntervalGram_affine]
    change (P.map F).map G=Q.map G
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hGF hF,hSect]
    have hPm : (P:Measure V[k]).map H=Measure.pi (fun i ↦ (P:Measure V[k]).map (fun f ↦ H f i)) :=
      hIndP.map_fun_eq_pi_map (fun i ↦ (hH i).measurable.aemeasurable)
    have hQm : (Q:Measure V[k]).map G=Measure.pi (fun i ↦ (Q:Measure V[k]).map (fun f ↦ G f i)) :=
      hIndQ.map_fun_eq_pi_map (fun i ↦ (hG i).measurable.aemeasurable)
    rw [hPm,hQm]
    congr 1
    funext i
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg (fun r : ProbabilityMeasure E ↦ (r:Measure E)) (hMarginal i)

end NHBandPoisson
