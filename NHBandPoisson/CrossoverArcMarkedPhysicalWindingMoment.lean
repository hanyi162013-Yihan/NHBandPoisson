module

public import NHBandPoisson.CrossoverArcMarkedReferenceLimit
public import NHBandPoisson.CrossoverArcPhysicalWindingMoment

/-! The Gaussian winding limit with zero-field spatial marks and a
separate bounded test of the log-mass path. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I" => (ℝ×P)×(ℝ×P)
local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

theorem exists_eventually_integral_sq_crossoverArcPhysicalMarkedCompanionProduct_winding_le
    (l k : ℕ→ℕ) (hl : ∀ j,3≤l j+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun j ↦ (l j+1:ℝ)/(k j+1)) atTop (𝓝 τ))
    (w : ℂ) (a g : ∀ j,Fin (l j+1)→ℂ) (hg : ∀ j i,‖g j i‖≤1) {B : ℝ} (hB : 0≤B) (ha : ∀ j i,‖a j i‖≤B) :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∀ ρ∈Ioc 0 r, ∀ᶠ j in atTop, ∀ m : ℤ,
      let W := ((k j+1:ℕ):ℝ)
      let ν := crossoverGaussianBlockLaw (l j+1)
      let L := crossoverArcCutPhysicalBackground (l:=l j) ρ (k j) m
      let F := crossoverArcCutGaussianMarkedCompanion ρ (k j) m w (a j) (g j)
      let H x := ‖L x*F x‖^2
      Integrable H (ν.prod ν) ∧
        crossoverRankOneReferenceWindingWeight 0 W (l j+1) m*(∫ x,H x ∂ν.prod ν)≤
          K*crossoverGaussianWindingWeight (3*(τ+1)) m := by
  let A := τ+1
  have hA : 0<A := by unfold A; positivity
  obtain ⟨r₁,K,hr₁,hK,N,H⟩ := exists_integral_norm_pow_crossoverArcCutPhysicalBackground_winding_le
    (p:=4) (by decide) hA
  obtain ⟨r₂,M,hr₂,hM,G⟩ := exists_eventually_integral_pow_crossoverArcCutGaussianMarkedCompanion_le
    l k hl hk hRatio w a g hg hB ha (n:=2) (by decide)
  refine ⟨min r₁ r₂,K+M,lt_min hr₁ hr₂,add_pos hK hM,?_⟩
  intro ρ hρ
  filter_upwards [hk.eventually_ge_atTop N,hRatio.eventually_le_const (lt_add_one τ),
    G ρ (hρ.2.trans (min_le_right _ _))] with j hj hAsp hG m
  let W := ((k j+1:ℕ):ℝ)
  let Z := ((l j+1:ℕ):ℝ)
  let ν := crossoverGaussianBlockLaw (l j+1)
  let L := crossoverArcCutPhysicalBackground (l:=l j) ρ (k j) m
  let F := crossoverArcCutGaussianMarkedCompanion ρ (k j) m w (a j) (g j)
  let v := crossoverRankOneReferenceWindingWeight 0 W (l j+1) m
  let q := crossoverGaussianWindingWeight (3*A) m
  have hW : 0<W := by unfold W; positivity
  have hZ : 0<Z := by unfold Z; positivity
  have hAZ : Z/W≤A := by simpa only [A,Z,W,Nat.cast_add_one] using hAsp
  obtain ⟨hiL,hbL⟩ := H (k j) hj (l j) (hl j) hAZ m ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  obtain ⟨hiF,hbF⟩ := hG m
  have hF : Measurable F := ((measurable_crossoverArcCenterMarkedReferenceValue (hl j) _ _ _ _ _ _).indicator
    (measurableSet_crossoverArcCenterRegularReferenceChart _ _ _)).comp
      (continuous_crossoverArcGaussianCompanionCoordinates _).measurable
  have hL := measurable_crossoverArcCutPhysicalBackground (hl j) ρ (k j) m
  have hD x : ‖L x*F x‖^2≤‖L x‖^4+‖F x‖^4 := by
    rw [norm_mul,mul_pow]
    nlinarith only [sq_nonneg (‖L x‖^2-‖F x‖^2),sq_nonneg (‖L x‖^2),sq_nonneg (‖F x‖^2)]
  have hiD : Integrable (fun x ↦ ‖L x‖^4+‖F x‖^4) (ν.prod ν) := hiL.add hiF
  have hi : Integrable (fun x ↦ ‖L x*F x‖^2) (ν.prod ν) := hiD.mono'
    (((hL.mul hF).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD x)
  have hv : 0≤v := (Real.exp_pos _).le
  have hvq : v≤q := by
    unfold v q
    rw [crossoverRankOneReferenceWindingWeight_eq 0 W (l j+1) m (by norm_num) hW (Nat.zero_lt_succ _)]
    apply crossoverGaussianWindingWeight_mono_time
    · positivity
    · change 3*(Z/W)/(2*(1-0))≤3*A
      linarith only [hAZ,hA]
  refine ⟨hi,?_⟩
  change v*(_ : ℝ)≤(K+M)*q
  apply (mul_le_mul_of_nonneg_left (integral_mono hi hiD hD) hv).trans
  rw [integral_add hiL hiF,mul_add,add_mul]
  exact add_le_add hbL ((mul_le_mul_of_nonneg_left hbF hv).trans ((mul_le_mul_of_nonneg_right hvq hM.le).trans_eq (mul_comm q M)))


def crossoverArcPhysicalMarkedCompanionWindingMoment {l : ℕ} (η : ℝ→ℂ) (ψ : P×P→ℂ)
    (ρ : ℝ) (k : ℕ) (a : Fin (l+1)→ℂ) : ℂ :=
  let W := ((k+1:ℕ):ℝ)
  let ν := crossoverGaussianBlockLaw (l+1)
  let b (i : Fin (l+1)) := η (quadraticRingSiteTime i)
  ∑' m : ℤ,(crossoverRankOneReferenceWindingWeight 0 W (l+1) m:ℂ)*
    ∫ x,ψ (crossoverArcPhysicalBackgroundPathPair k m x).2*
      (crossoverArcCutPhysicalBackground ρ k m x*crossoverArcCutGaussianMarkedCompanion ρ k m 0 a b x) ∂ν.prod ν

theorem exists_tendsto_crossoverArcPhysicalMarkedCompanionWindingMoment_of_discrepancy
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (η : ℝ→ℂ) (hη : Measurable η) (hη₁ : ∀ t,‖η t‖≤1)
    (hηc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt η t)
    (ηₙ : ℕ→ℝ→ℂ) (hηₙ : ∀ n t,‖ηₙ n t‖≤1)
    (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (ηₙ n) η) atTop (𝓝 0))
    (ψ : P×P→ℂ) (hψ : Continuous ψ) {M : ℝ} (_hM : 0≤M) (hψM : ∀ p,‖ψ p‖≤M) :
    let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance zero_lt_one le_rfl q)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/2)
    let z := crossoverReferenceLowerAngularLimit 0 τ
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (Real.exp z*c)) ∧
      ∀ (a : ∀ n,Fin (l n+1)→ℂ)
        {B₀ : ℝ} (_hB : 0≤B₀) (_ha : ∀ n i,‖a n i‖≤B₀),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          let D (m : ℤ) := (G.prod B).prod (G.prod (B.map (fun f : P ↦ f+crossoverWindingPath m)))
          Tendsto (fun n ↦ crossoverArcPhysicalMarkedCompanionWindingMoment (ηₙ n) ψ ρ (k n) (a n)) atTop
            (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight (3*τ/2) m:ℂ)*
              ∫ x : I,ψ (x.1.2,x.2.2)*((Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*
                crossoverArcZeroMarkedPathReadout η (crossoverArcLogAngleFields (x.1.2,x.2.2))) ∂(D m : Measure I))) := by
  intro q G B z
  obtain ⟨c,hc,hMass,H⟩ := exists_tendsto_crossoverArcPhysicalBackground_jointLaw_withIntensity hτ l k hl hk hLen hRatio
  refine ⟨c,hc,hMass,?_⟩
  intro a B₀ hB ha
  let b (n : ℕ) (i : Fin (l n+1)) := ηₙ n (quadraticRingSiteTime i)
  obtain ⟨r,K,hr,hK,HK⟩ := exists_eventually_integral_sq_crossoverArcPhysicalMarkedCompanionProduct_winding_le
    l k hLen hk hτ hRatio 0 a b (fun n _ ↦ hηₙ n _) hB ha
  refine ⟨r,hr,?_⟩
  intro ρ hρ D
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  have hν (n : ℕ) : (ν n : Measure Ω[l n])=
      (crossoverGaussianBlockLaw (l n+1)).prod (crossoverGaussianBlockLaw (l n+1)) := rfl
  let W (n : ℕ) := (k n+1:ℝ)
  let T n := 3*((l n+1:ℝ)/W n)/2
  let T₀ := 3*τ/2
  let v n m := crossoverRankOneReferenceWindingWeight 0 (W n) (l n+1) m
  let v₀ m := crossoverGaussianWindingWeight T₀ m
  let g m := crossoverGaussianWindingWeight (3*(τ+1)) m
  let ψN n m (x : Ω[l n]) := ψ (crossoverArcPhysicalBackgroundPathPair (k n) m x).2
  let Raw n m (x : Ω[l n]) := ((crossoverArcPhysicalBackgroundPathPair (k n) m x).1,
    crossoverArcCutGaussianMarkedCompanion ρ (k n) m 0 (a n) (b n) x)
  let Y n m (x : Ω[l n]) := (ψN n m x*(Raw n m x).1,(Raw n m x).2)
  let F₀ n m (x : Ω[l n]) := crossoverArcCutPhysicalBackground ρ (k n) m x*
    crossoverArcCutGaussianMarkedCompanion ρ (k n) m 0 (a n) (b n) x
  let F n m (x : Ω[l n]) := ψN n m x*F₀ n m x
  let p (x : ℂ × ℂ) := x.1*x.2
  let f (m : ℤ) (x : I) := (ψ (x.1.2,x.2.2)*(Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ))),
    crossoverArcZeroMarkedPathReadout η (crossoverArcLogAngleFields (x.1.2,x.2.2)))
  let Q m := (D m).map (p ∘ f m)
  let S n m := crossoverRankOneRegularChartReference (l:=l n) ρ (k n) 0 m
  have hW n : 0<W n := by unfold W; positivity
  have hT₀ : 0<T₀ := by unfold T₀; positivity
  have hT : Tendsto T atTop (𝓝 T₀) := by
    simpa only [T,T₀,W,Nat.cast_add_one] using (hRatio.const_mul 3).div_const 2
  have heq n m : v n m=crossoverGaussianWindingWeight (T n) m := by
    simpa only [v,T,Nat.cast_add_one,sub_zero,mul_one] using
      crossoverRankOneReferenceWindingWeight_eq 0 (W n) (l n+1) m (by norm_num) (hW n) (Nat.zero_lt_succ _)
  have hv m : Tendsto (fun n ↦ v n m) atTop (𝓝 (v₀ m)) := by
    simp_rw [heq]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x:=2*Real.pi^2)).div hT hT₀.ne').neg.mul_const ((m:ℝ)^2))
  have hψN n m : Measurable (ψN n m) := hψ.measurable.comp
    (measurable_crossoverArcPhysicalBackgroundPathPair (hLen n) _ _).snd
  have hRawY n m : Measurable (Raw n m) := (measurable_crossoverArcPhysicalBackgroundPathPair (hLen n) _ _).fst.prodMk
      (((measurable_crossoverArcCenterMarkedReferenceValue (hLen n) _ _ _ _ _ _).indicator
        (measurableSet_crossoverArcCenterRegularReferenceChart _ _ _)).comp
        (continuous_crossoverArcGaussianCompanionCoordinates _).measurable)
  have hY n m : Measurable (Y n m) := ((hψN n m).mul (hRawY n m).fst).prodMk (hRawY n m).snd
  have hp : Continuous p := continuous_fst.mul continuous_snd
  have hf m : Continuous (f m) := by
    have hpath : Continuous (fun x : I ↦ (x.1.2,x.2.2)) := continuous_fst.snd.prodMk continuous_snd.snd
    have hs : Continuous (fun x : I ↦ Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ))) := by fun_prop
    exact ((hψ.comp hpath).mul hs).prodMk (((continuous_crossoverArcZeroMarkedPathReadout η hη hη₁ hηc).comp continuous_crossoverArcLogAngleFields).comp hpath)
  have hmap {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
      (μ : ProbabilityMeasure X) (U : X→Y) (hU : Measurable U) (V : Y→Z) (hV : Measurable V) :
      (μ.map U).map V=μ.map (V ∘ U) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hV hU
  have hJoint (m : ℤ) : Tendsto (fun n ↦ (ν n).map (Y n m)) atTop (𝓝 ((D m).map (f m))) := by
    let y (x : I) :=
      (Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)),x.1.2,x.2.2)
    let G (u : ℂ×(P×P)) := (ψ u.2*u.1,u.2)
    let g (n : ℕ) (x : Ω[l n]) := ψN n m x*(crossoverArcPhysicalBackgroundPathPair (k n) m x).1
    have hG : Continuous G := ((hψ.comp continuous_snd).mul continuous_fst).prodMk continuous_snd
    have hy : Continuous y := by unfold y; fun_prop
    have hg n : Measurable (g n) := (hψN n m).mul
      (measurable_crossoverArcPhysicalBackgroundPathPair (hLen n) _ _).fst
    have hBg := (ProbabilityMeasure.continuous_map hG).continuousAt.tendsto.comp (H m)
    change Tendsto (fun n ↦ ((ν n).map (crossoverArcPhysicalBackgroundPathPair (k n) m)).map G)
      atTop (𝓝 (((D m).map y).map G)) at hBg
    rw [hmap _ _ hy.measurable G hG.measurable] at hBg
    have hBg' := hBg.congr (fun n ↦ hmap _ _ (measurable_crossoverArcPhysicalBackgroundPathPair (hLen n) _ _) G hG.measurable)
    have h := tendsto_crossoverArcJointMarkedRegularCompanion_of_discrepancy ν l k hLen hl hk hτ hRatio
      m hρ.1 a hB ha η hη hη₁ hηc ηₙ hηₙ hDisc
      (fun n ↦ crossoverArcGaussianCompanionCoordinates (l:=l n) (W n))
      (fun n ↦ (continuous_crossoverArcGaussianCompanionCoordinates (W n)).measurable) g hg
      ((D m).map (G ∘ y)) hBg'
    let F (u : ℂ×(P×P)) := (u.1,crossoverArcZeroMarkedPathReadout η (crossoverArcLogAngleFields u.2))
    have hF : Continuous F := continuous_fst.prodMk
      (((continuous_crossoverArcZeroMarkedPathReadout η hη hη₁ hηc).comp continuous_crossoverArcLogAngleFields).comp continuous_snd)
    change Tendsto (fun n ↦ (ν n).map (Y n m)) atTop (𝓝 (((D m).map (G ∘ y)).map F)) at h
    rw [hmap _ _ (hG.comp hy).measurable F hF.measurable] at h
    exact h
  have hRaw m : Tendsto (fun n ↦ (ν n).map (p ∘ Y n m)) atTop (𝓝 (Q m)) := by
    have h := (ProbabilityMeasure.continuous_map hp).continuousAt.tendsto.comp (hJoint m)
    change Tendsto (fun n ↦ ((ν n).map (Y n m)).map p) atTop (𝓝 (((D m).map (f m)).map p)) at h
    rw [hmap _ _ (hf m).measurable p hp.measurable] at h
    exact h.congr fun n ↦ hmap _ _ (hY n m) p hp.measurable
  have hF n m : Measurable (F n m) := (hψN n m).mul
    ((measurable_crossoverArcCutPhysicalBackground (hLen n) _ _ _).mul
      (hRawY n m).snd)
  have hBulk : (1:ℝ)≤1-‖(0:ℂ)‖^2 := by norm_num
  have hBad m := tendsto_measureReal_crossoverRankOneRegularChartReference_compl zero_lt_one le_rfl hρ.1
    (fun _ ↦ (0:ℂ)) (Eventually.of_forall fun _ ↦ hBulk) l k hl hk (by simpa using hRatio) m
  have h := tendsto_tsum_crossoverArcWindingFirstMoment_of_weightedSq ν Q (fun n m ↦ p ∘ Y n m) F S v v₀ g
    (summable_crossoverGaussianWindingWeight (by positivity : 0<3*(τ+1))) (fun _ ↦ Real.exp_pos _) hv
    (fun n m ↦ hp.measurable.comp (hY n m)) hF hRaw (by
      intro n m x hx
      change x∈crossoverRankOneRegularChartReference ρ (k n) 0 m at hx
      simp only [F,F₀,crossoverArcCutPhysicalBackground,indicator_of_mem hx]
      change ψN n m x*((Raw n m x).1*(Raw n m x).2)=
        (ψN n m x*(Raw n m x).1)*(Raw n m x).2
      exact (mul_assoc _ _ _).symm) hBad (K:=M^2*K) (by
      filter_upwards [HK ρ hρ,hRatio.eventually_le_const (lt_add_one τ)] with n hn hn' m
      have hV : 0≤v n m := Real.exp_nonneg _
      obtain ⟨hInt,hBound⟩ := hn m
      have hPoint (x : Ω[l n]) : ‖F n m x‖^2≤M^2*‖F₀ n m x‖^2 := by
        rw [show F n m x=ψN n m x*F₀ n m x from rfl,norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hψM _) _) (sq_nonneg _)
      have hDom : Integrable (fun x ↦ M^2*‖F₀ n m x‖^2) (ν n : Measure Ω[l n]) :=
        hInt.const_mul _
      have hFi : Integrable (fun x ↦ ‖F n m x‖^2) (ν n : Measure Ω[l n]) :=
        hDom.mono' ((hF n m).norm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hPoint x))
      refine ⟨hV,?_,hFi,?_⟩
      · rw [heq]
        apply crossoverGaussianWindingWeight_mono_time
        · unfold T; positivity [hW n]
        · unfold T W
          linarith only [hn',hτ]
      · have hBase : v n m*(∫ x,‖F₀ n m x‖^2 ∂(ν n : Measure Ω[l n]))≤K*g m := by
          simpa only [v,W,Nat.cast_add_one,hν,F₀,g] using hBound
        calc
          _ ≤ v n m*(∫ x,M^2*‖F₀ n m x‖^2 ∂(ν n : Measure Ω[l n])) :=
            mul_le_mul_of_nonneg_left (integral_mono hFi hDom hPoint) hV
          _ = M^2*(v n m*(∫ x,‖F₀ n m x‖^2 ∂(ν n : Measure Ω[l n]))) := by
            rw [integral_const_mul,mul_left_comm]
          _ ≤ (M^2*K)*g m := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hBase (sq_nonneg M))
  have hInt m : (∫ z : ℂ,z ∂(Q m : Measure ℂ))=∫ x : I,p (f m x) ∂(D m : Measure I) := by
    unfold Q
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (hp.comp (hf m)).measurable.aemeasurable continuous_id.aestronglyMeasurable
  simp_rw [hInt] at h
  simpa only [p,f,mul_assoc,F,F₀,ψN,b,hν,v,W,Nat.cast_add_one,v₀,T₀,
    crossoverArcPhysicalMarkedCompanionWindingMoment] using h

theorem exists_tendsto_crossoverArcPhysicalMarkedCompanionWindingMoment_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (η : ℝ→ℂ) (hη : Measurable η) (hη₁ : ∀ t,‖η t‖≤1)
    (hηc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt η t)
    (ψ : P×P→ℂ) (hψ : Continuous ψ) {M : ℝ} (hM : 0≤M) (hψM : ∀ p,‖ψ p‖≤M) :
    let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance zero_lt_one le_rfl q)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/2)
    let z := crossoverReferenceLowerAngularLimit 0 τ
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (Real.exp z*c)) ∧
      ∀ (a : ∀ n,Fin (l n+1)→ℂ)
        {B₀ : ℝ} (_hB : 0≤B₀) (_ha : ∀ n i,‖a n i‖≤B₀),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          let D (m : ℤ) := (G.prod B).prod (G.prod (B.map (fun f : P ↦ f+crossoverWindingPath m)))
          Tendsto (fun n ↦ crossoverArcPhysicalMarkedCompanionWindingMoment η ψ ρ (k n) (a n)) atTop
            (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight (3*τ/2) m:ℂ)*
              ∫ x : I,ψ (x.1.2,x.2.2)*((Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*
                crossoverArcZeroMarkedPathReadout η (crossoverArcLogAngleFields (x.1.2,x.2.2))) ∂(D m : Measure I))) :=
  exists_tendsto_crossoverArcPhysicalMarkedCompanionWindingMoment_of_discrepancy hτ l k hl hk hLen hRatio
    η hη hη₁ hηc (fun _ ↦ η) (fun _ ↦ hη₁) (by simpa using tendsto_const_nhds) ψ hψ hM hψM

end NHBandPoisson
