module

public import NHBandPoisson.CrossoverScalarCubicIndependentBridgePath
public import NHBandPoisson.CrossoverRankOneSpatialOverlapLimit
public import NHBandPoisson.WeakProbabilityCouplingTail

/-! The cubic and pinned physical reference path converge
jointly to independent limits at each fixed winding. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 2700000 in
theorem tendsto_crossoverScalarCubic_pinnedBridgePath_productLaw
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → Icc (0:ℝ) (1-δ)) (q₀ : Icc (0:ℝ) (1-δ)) (hq : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n) (hτ : 0≤τ)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    let G := zeroMeanGaussianLaw (crossoverScalarCubicVariance hδ hδ₁ q₀)
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-(q₀:ℝ))))
    Tendsto (fun n ↦ (crossoverGaussianBlockProbability (l n+1)).map (fun x ↦
      (crossoverScalarCubicStatistic (l n+1) (q n:ℝ) x,
       crossoverRankOneScalarReferencePath (q n:ℝ) (W n) x+crossoverWindingPath m)))
      atTop (𝓝 (G.prod (B.map (fun f : P ↦ f+crossoverWindingPath m)))) := by
  intro G B
  let L n := l n+1
  let ν n := crossoverGaussianBlockProbability (L n)
  let Q := crossoverBrownianBridgePathLaw 1
  let A := |τ|+1
  let c (n : ℕ) := Real.sqrt ((L n:ℝ)/W n)
  let b (n : ℕ) := c n*ringGaussianBridgeAmplitude (q n:ℝ)
  let b₀ := Real.sqrt τ*ringGaussianBridgeAmplitude (q₀:ℝ)
  let d := crossoverWindingPath m
  let F (n : ℕ) (x : Fin (L n) → ℝ) := (crossoverScalarCubicStatistic (L n) (q n:ℝ) x,
    ringIidGaussianPathSample (l n) x)
  let X (n : ℕ) (x : Fin (L n) → ℝ) := ((F n x).1,b n • (F n x).2+d)
  let Y (n : ℕ) (x : Fin (L n) → ℝ) :=
    ((F n x).1,crossoverRankOneScalarReferencePath (q n:ℝ) (W n) x+d)
  let T (p : ℝ × (ℝ × P)) := Prod.map (id : ℝ → ℝ) (fun f : P ↦ p.1 • f+d) p.2
  let B' := Q.map (fun f : P ↦ b₀ • f+d)
  have hF (n : ℕ) : Continuous (F n) :=
    (continuous_crossoverScalarCubicStatistic (L n) (q n:ℝ)).prodMk (continuous_ringIidGaussianPathSample (l n))
  have hT : Continuous T := by
    change Continuous (fun p : ℝ × (ℝ × P) ↦ (p.2.1,p.1 • p.2.2+d))
    fun_prop
  have hX (n : ℕ) : Measurable (X n) :=
    (hT.comp (continuous_const.prodMk (hF n))).measurable
  have hY (n : ℕ) : Measurable (Y n) :=
    ((continuous_fst.comp (hF n)).prodMk
      ((continuous_crossoverRankOneScalarReferencePath (q n:ℝ) (W n)).add_const d)).measurable
  have hqR : Tendsto (fun n ↦ (q n:ℝ)) atTop (𝓝 (q₀:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hq
  have hq₀ : (q₀:ℝ)<1 := by linarith only [q₀.property.2,hδ]
  have hb : Tendsto b atTop (𝓝 b₀) :=
    ((Real.continuous_sqrt.tendsto _).comp hRatio).mul (tendsto_ringGaussianBridgeAmplitude hq₀ hqR)
  have hIid := tendsto_crossoverScalarCubic_iidBridgePath_productLaw hδ hδ₁ q q₀ hq l hl
  have hApprox : Tendsto (fun n ↦ (ν n).map (X n)) atTop (𝓝 (G.prod B')) := by
    have h := (continuous_probabilityMeasure_map_of_joint_continuous hT).continuousAt.tendsto.comp
      (hb.prodMk_nhds hIid)
    have hG : G.map id=G := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
    have hTarget : (G.prod Q).map (fun z ↦ T (b₀,z))=G.prod B' := by
      change (G.prod Q).map (Prod.map id (fun f : P ↦ b₀ • f+d))=G.prod B'
      rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id
        (show Continuous (fun f : P ↦ b₀ • f+d) by fun_prop).measurable,hG]
    change Tendsto (fun n ↦ ((ν n).map (F n)).map (fun z ↦ T (b n,z)))
      atTop (𝓝 ((G.prod Q).map (fun z ↦ T (b₀,z)))) at h
    rw [hTarget] at h
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map ((hT.comp (continuous_const.prodMk continuous_id)).measurable) (hF n).measurable
  have hTail (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (ν n : Measure (Fin (L n) → ℝ)).real {x | ε<dist (Y n x) (X n x)}) atTop (𝓝 0) := by
    let K := Real.sqrt A*(24/δ^2)
    have hK : 0<K := by unfold K A; positivity
    have hL : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
    have hU := (tendsto_inv_atTop_zero.comp hL).const_mul (3/(ε/K)^4)
    rw [mul_zero] at hU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [(tendsto_atTop.1 hl) 1,
      hRatio.abs.eventually_lt_const (show |τ|<A by unfold A; linarith)] with n hLen hR
    let κ := crossoverScalarARScale (q n:ℝ)
    let r := crossoverScalarARParameter (q n:ℝ)
    obtain ⟨hκ,hr,hd,he⟩ := crossoverScalarAR_coefficients (q n).property.1 hδ hδ₁ (q n).property.2
    have hκ' : 0<κ := (by norm_num : (0:ℝ)<1/9).trans_le hκ
    have hr' : |r|<1 := hr.trans_lt (by linarith only [hδ])
    have hAmp : (Real.sqrt κ)⁻¹/(1-r)=ringGaussianBridgeAmplitude (q n:ℝ) :=
      ringCyclicGaussianVarianceScale_eq hκ' hr' (by linarith only [hd]) (by linarith only [he])
    have hcn : c n≤Real.sqrt A := Real.sqrt_le_sqrt ((le_abs_self ((L n:ℝ)/W n)).trans hR.le)
    have hBound (x : Fin (L n) → ℝ) : dist (Y n x) (X n x)≤K*(‖x‖/Real.sqrt (L n:ℝ)) := by
      rw [Prod.dist_eq,show (Y n x).1=(X n x).1 from rfl,dist_self,max_eq_right dist_nonneg]
      change dist (crossoverRankOneScalarReferencePath (q n:ℝ) (W n) x+d)
        (b n • ringIidGaussianPathSample (l n) x+d)≤_
      rw [dist_add_right,dist_eq_norm,crossoverRankOneScalarReferencePath,
        ringIncrementPathReadout_crossoverRankOneScalarReference (q n).property.1 hδ hδ₁
          (q n).property.2 (hW n) (by omega)]
      unfold b
      rw [← smul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h := norm_ringCyclicGaussianPathSample_sub_le hδ hκ hr (l n) x
      rw [hAmp] at h
      exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hcn (by positivity)).trans_eq (by unfold K; ring))
    let R := (ε/K)*Real.sqrt (L n:ℝ)
    have hS : 0<Real.sqrt (L n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
    have hSub : {x : Fin (L n) → ℝ | ε<dist (Y n x) (X n x)}⊆{x | R<‖x‖} := by
      intro x hx
      have h := (show ε<dist (Y n x) (X n x) from hx).trans_le (hBound x)
      exact (lt_div_iff₀ hS).mp ((div_lt_iff₀ hK).mpr (by linarith only [h]))
    refine ((measureReal_mono hSub).trans
      (measureReal_standardGaussianProduct_norm_gt_le _ (mul_pos (div_pos hε hK) hS))).trans_eq ?_
    unfold R
    rw [mul_pow,show (4:ℕ)=2*2 by decide,pow_mul (Real.sqrt _) 2 2,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    simp only [Function.comp_apply]
    field_simp [(div_pos hε hK).ne',show (L n:ℝ)≠0 by positivity]
  have hJ := tendsto_probabilityMeasure_map_of_coupling_tail ν (fun n ↦ (hX n)) hY hApprox hTail
  have hMarg : Tendsto (fun n ↦ (ν n).map (fun x ↦ (Y n x).2)) atTop (𝓝 B') := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hJ continuous_snd
    rw [ProbabilityMeasure.map_snd_prod] at h
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_snd (hY n)
  have hR : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRatio
  have hPath : Tendsto (fun n ↦ (ν n).map (fun x ↦ (Y n x).2)) atTop
      (𝓝 (B.map (fun f : P ↦ f+d))) := by
    refine (tendsto_crossoverGaussianWindingPathLaw (fun n ↦ (q n:ℝ)) q₀.property.1 hq₀ hδ hδ₁
      (fun n ↦ (q n).property.1) (fun n ↦ (q n).property.2) hqR l hl W hW hτ hR m).congr' ?_
    filter_upwards [(tendsto_atTop.1 hl) 1] with n hn
    have hh := map_crossoverRankOneInnovationLaw_path (q n).property.1 hδ hδ₁
      (q n).property.2 (hW n) (by omega : 2≤l n+1) m
    have hCast : (l n+1:ℝ)=((l n+1:ℕ):ℝ) := by norm_cast
    rw [hCast]
    exact hh.symm
  have he : B'=B.map (fun f : P ↦ f+d) := tendsto_nhds_unique hMarg hPath
  rwa [he] at hJ

end NHBandPoisson
