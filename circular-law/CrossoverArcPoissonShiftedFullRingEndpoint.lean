module

public import CrossoverArcPoissonBalancedTransport
public import CrossoverArcPoissonRestriction
public import NHBandPoisson.CrossoverPoissonRestrictionRate
public import NHBandPoisson.CrossoverCountTransportTriangle

/-! The shifted full-ring count law and the independent Poisson law
couple at the Poisson endpoint rate on fixed rectangular windows. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 8000000 in
theorem exists_eventually_crossoverArcPoissonShiftedFullRingEndpoint
    {I : Type*} [Fintype I] (a₁ a₂ b₁ b₂ : I→ℝ)
    (ha : ∀ i,a₁ i≤a₂ i) (hb : ∀ i,b₁ i≤b₂ i)
    {D : I→Set ℂ} (hEq : ∀ i,D i=planarClosedRectangle (a₁ i) (a₂ i) (b₁ i) (b₂ i))
    (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (hVol : 0<volume.real (⋃ i,D i))
    {d : ℝ} (hd : 0<d) (hDiam : ∀ u∈⋃ i,D i,∀ v∈⋃ i,D i,‖v-u‖≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ T : ℝ in atTop, 3≤T ∧
      let q := ⌈1/((Real.log T/T^2)^(1/3:ℝ))⌉₊
      ∀ (l k : ℕ→ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
        (∀ n,3≤l n+1) → Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)) →
        ∀ᶠ n in atTop,
          let B := crossoverArcLatticePartition (l n+1) q
          let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
          let rate i := (volume (D i)/ENNReal.ofReal Real.pi).toNNReal
          ∃ Γ : Measure ((I→ℕ)×(I→ℕ)),
            Γ.map Prod.fst=crossoverFullRingShiftedCountLaw (W:=1+k n) B ε (T^10) D ∧
            Γ.map Prod.snd=poissonCountVectorLaw rate ∧
            (∫⁻ p,crossoverCountTransportCost p ∂Γ) ≤
              ENNReal.ofReal (C*crossoverPoissonEndpointRate T) := by
  classical
  choose c C hc hC hRect using fun i : I ↦
    exists_eventually_crossoverArcPoissonRectangleRestriction (a₁ i) (a₂ i) (b₁ i) (b₂ i) (ha i) (hb i)
  let c₀ := (1+∑ i,(c i)⁻¹)⁻¹
  have hc₀ : 0<c₀ := inv_pos.mpr
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hc i).le))
  have hc₀le (i : I) : c₀≤c i := by
    have h := Finset.single_le_sum (f:=fun j : I ↦ (c j)⁻¹) (fun j _ ↦ inv_nonneg.mpr (hc j).le)
      (Finset.mem_univ i)
    have h' : (c i)⁻¹≤1+∑ j,(c j)⁻¹ := by linarith only [h]
    simpa only [c₀,inv_inv] using inv_anti₀ (inv_pos.mpr (hc i)) h'
  let S := ∑ i,C i
  let v := volume.real (⋃ i,D i)
  let A := 16/c₀
  let P := v^2/Real.pi^2*(2+458/9)+4*v*d^2/(Real.pi*Real.log 2)+v/Real.pi*Real.sqrt 229
  have hS : 0≤S := Finset.sum_nonneg fun i _ ↦ hC i
  have hA : 0≤A := by unfold A; positivity
  have hP : 0≤P := by unfold P v; positivity
  refine ⟨S*(2*A+400)+(3*P+1),by positivity,?_⟩
  filter_upwards [eventually_crossoverPoissonRestrictionRate hc₀] with T hRate
  obtain ⟨hT,hRate⟩ := hRate
  refine ⟨hT,?_⟩
  intro q l k hl hk hLen hRatio
  have hT₀ : 0<T := by linarith
  have hτ : 0<2*T/3 := by positivity
  have hT' : 2≤3*(2*T/3)/2 := by linarith
  have hτT : 3*(2*T/3)/2=T := by ring
  have hq : 0<q := (crossoverPoissonArcBalance hT (le_refl (0:ℝ))).1
  let r := A*Real.log T/T
  let δ := (T^16)⁻¹
  let K := T^10
  let J₀ := T^12
  let Z := Real.exp (-c₀*T*r)+δ
  let L := ((q:ℝ)+1)*(1+K)*(1+Real.log J₀)*Z+1/J₀+r+Z
  obtain ⟨hr,hFit,hRL⟩ := hRate
  have hδ : 0<δ := by unfold δ; positivity
  have hK : 0<K := by unfold K; positivity
  have hJ : 2≤J₀ := by
    unfold J₀
    exact (show (2:ℝ)≤3^12 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num : 0≤(3:ℝ)) hT _)
  have hRate₀ : 0<crossoverPoissonEndpointRate T := by
    unfold crossoverPoissonEndpointRate
    have h : 0<Real.log T := Real.log_pos (by linarith)
    positivity
  have hComp (i : I) : IsCompact (D i) := by
    rw [hEq i]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have h₂ := eventually_exists_crossoverArcPoissonBalancedTransport hT l k hl hk hLen hRatio
    hComp hDis hVol hd hDiam hRate₀
  have h₁ := Filter.eventually_all.mpr fun i : I ↦ hRect i hτ hT' l k hl hk hLen hRatio
    hq hr hFit hK.le hJ hδ
  filter_upwards [h₁,h₂] with n hRectN hPoisson
  obtain ⟨hqL,Γ₂,h₂L,h₂R,h₂Cost⟩ := hPoisson
  let B := crossoverArcLatticePartition (l n+1) q
  let V j := crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
    (crossoverArcDiscreteInterval (l n) (crossoverArcReciprocalLength hq))
  let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let μ := matrixLaw (1+k n) (l n+1)
  let N (t : Fin q→ℂ) (X : BandMatrix (1+k n) (l n+1)) i :=
    crossoverArcWindowEquationCount Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε (D i)
  let M (t : Fin q→ℂ) (X : BandMatrix (1+k n) (l n+1)) i :=
    ∑ j,crossoverArcShiftedWindowCount (V j) 0 ε (D i) (X,t j)
  have hWindow (i : I) (t : Fin q→ℂ) (ht : ∀ j,‖t j‖≤K) :
      (∫⁻ X,ENNReal.ofReal |(N t X i:ℝ)-(M t X i:ℝ)| ∂μ)≤ENNReal.ofReal (C i*((q:ℝ)*L)) := by
    obtain ⟨hqL',hi⟩ := hRectN i
    have h := hi t ht
    simp only [N,M,hEq,Nat.cast_sum,hτT] at h ⊢
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hC i)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hExp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg (hc₀le i)) hT₀.le) hr.le)
    unfold L Z
    gcongr
    positivity [Real.log_nonneg (by linarith : 1≤J₀)]
  have hL : 0≤L := by unfold L Z; positivity [Real.log_nonneg (by linarith : 1≤J₀)]
  have hCost (t : Fin q→ℂ) (ht : ∀ j,‖t j‖≤K) :
      (∫⁻ X,crossoverCountTransportCost (N t X,M t X) ∂μ)≤
        ENNReal.ofReal (S*(2*A+400)*crossoverPoissonEndpointRate T) := by
    have hm i : Measurable (fun X ↦ ENNReal.ofReal |(N t X i:ℝ)-(M t X i:ℝ)|) := by
      have hN : Measurable (fun X ↦ N t X i) := measurable_crossoverArcWindowEquationCount _ _ _ (hComp i)
      have hM (j : Fin q) : Measurable (fun X : BandMatrix (1+k n) (l n+1) ↦
          crossoverArcShiftedWindowCount (V j) 0 ε (D i) (X,t j)) :=
        (measurable_crossoverArcShiftedWindowCount (W:=1+k n) (V j) 0 ε (hComp i)).comp
          (measurable_id.prodMk measurable_const)
      have hM' : Measurable (fun X ↦ M t X i) := Finset.measurable_sum _ fun j _ ↦ hM j
      have hCast : Measurable (fun u : ℕ ↦ (u:ℝ)) := Measurable.of_discrete
      exact ((hCast.comp hN).sub (hCast.comp hM')).abs.ennreal_ofReal
    simp only [crossoverCountTransportCost,crossoverCountVectorCost]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    rw [lintegral_finsetSum _ (fun i _ ↦ hm i)]
    refine (Finset.sum_le_sum fun i _ ↦ hWindow i t ht).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ mul_nonneg (hC i) (mul_nonneg (Nat.cast_nonneg _) hL)),← Finset.sum_mul]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [L,K,J₀,Z,δ] using hRL) hS
  obtain ⟨Γ₁,h₁L,h₁R,h₁Cost⟩ := exists_crossoverFullRingShiftedCountTransport B V ε hK D hComp hCost
  let ν := Measure.pi (fun _ : Fin q ↦ crossoverArcUniformDiskShift K)
  have : IsProbabilityMeasure (crossoverArcUniformDiskShift K) := isProbabilityMeasure_crossoverArcUniformDiskShift hK
  have hμ : IsProbabilityMeasure ((μ.prod ν).map (fun p ↦ M p.2 p.1)) := by
    apply (Measure.isProbabilityMeasure_map_iff _).mpr inferInstance
    apply Measurable.aemeasurable
    apply Measurable.of_eval
    intro i
    apply Finset.measurable_sum
    intro j _
    exact (measurable_crossoverArcShiftedWindowCount _ _ _ (hComp i)).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  let : IsProbabilityMeasure (crossoverArcShiftedCountLaw (W:=1+k n) V (fun _ ↦ 0) ε K D) := hμ
  obtain ⟨Γ,hΓL,hΓR,hΓCost⟩ := exists_crossoverCountTransport_glue h₁L h₁R h₂L h₂R
  refine ⟨Γ,hΓL,hΓR,hΓCost.trans ((add_le_add h₁Cost h₂Cost).trans_eq ?_)⟩
  change ENNReal.ofReal (S*(2*A+400)*crossoverPoissonEndpointRate T)+
    ENNReal.ofReal (3*P*crossoverPoissonEndpointRate T+crossoverPoissonEndpointRate T)=_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NHBandPoisson
