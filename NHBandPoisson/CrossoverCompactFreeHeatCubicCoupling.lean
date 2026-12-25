module

public import NHBandPoisson.CrossoverCompactCoupledPrefixLimit
public import NHBandPoisson.CrossoverCompactCubicSparseReplacement
public import NHBandPoisson.CrossoverCompactCoupledLogStep
public import NHBandPoisson.FiniteProductMismatchCountLimit

/-! On the same free coupling that controls all group prefixes,
the scaled linear-filter compact cubic can be replaced by the
cubic of the Gaussian logarithms. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

def crossoverCompactLinearCubicPhase {k L : ℕ} (q W : ℝ)
    (x : Fin L→Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  let p := (finRotate L).symm
  let a := ginibreAngularIncrementWeight q
  let X := ginibreCyclicLinearFilterInverse p a (1-a) L x
  W*∑ i,(ginibreAngularLogCubic q (X (p i)) (X i)).im

set_option maxHeartbeats 11000000 in
theorem exists_crossoverCompactFreeHeatGaussianCubicCoupling (k : ℕ) (hk : 0<k)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (t q W : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (hAL : ∀ᶠ n in atTop,(L n:ℝ)*t n≤A)
    (hBulk : ∀ᶠ n in atTop,0<L n ∧ 0≤q n ∧ q n≤1-δ ∧ 0≤W n ∧ W n*t n≤B)
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let G := ComplexUnitary (Fin k)
    let X := Fin k×Fin k→ℝ
    let E n := @ginibreHermitianCoordinateExp k ∘ crossoverCompactHeatCoordinates (t n)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    ∃ (ζ : G→Matrix (Fin k) (Fin k) ℂ) (C : ℕ→Measure (G×X)) (εLog : ℝ),
      0<εLog ∧ εLog≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<εLog → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,εLog≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ n,(C n).map Prod.fst=η n) ∧ (∀ n,(C n).map Prod.snd=γ) ∧
      (∀ ε>0,Tendsto (fun n ↦
        (Measure.pi (fun _ : Fin (L n) ↦ C n)) {x | ∃ j : Fin (L n+1),
          let u := ginibreOrderedFinProduct (Prod.fst ∘ x ∘ Fin.castLE (show j.val≤L n by omega))
          let v := ginibreOrderedFinProduct (E n ∘ Prod.snd ∘ x ∘ Fin.castLE (show j.val≤L n by omega))
          ε≤ginibreUnitaryChordalLength (u⁻¹*v)}) atTop (𝓝 0)) ∧
      ∀ ε>0,Tendsto (fun n ↦ (Measure.pi (fun _ : Fin (L n) ↦ C n)) {x |
        ε≤|crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ Prod.fst ∘ x)-
          crossoverCompactLinearCubicPhase (q n) (W n)
            (crossoverCompactGaussianStepLog (t n) ∘ Prod.snd ∘ x)|}) atTop (𝓝 0) := by
  intro G X E η γ
  classical
  let : BorelSpace (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (BorelSpace (Fin k→Fin k→ℂ))
  have hNorm : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ ‖A‖) :=
    (show Continuous (fun A : Matrix (Fin k) (Fin k) ℂ ↦ ‖A‖) from continuous_norm).measurable
  obtain ⟨C,K,hK,h₁,h₂,hRate,hPrefix⟩ :=
    exists_crossoverCompactFreeHeatGaussianPrefixCoupling_rate k hk t ht hT L A hA hAL
  obtain ⟨εLog,ζ,hεLog,hεδ,hζ,hOdd,hHerm,hExp,hZero,hSize,hMom⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk δLog s hLog hs
  refine ⟨ζ,C,εLog,hεLog,hεδ,hζ,hOdd,hHerm,hExp,hZero,hSize,h₁,h₂,hPrefix,?_⟩
  obtain ⟨ρ,hρ,hRead⟩ := exists_crossoverCompactHeatLog_eq_gaussianStepLog k hεLog
    (fun u hu ↦ (hExp u hu).1)
  obtain ⟨D,hD,hHeat⟩ := hMom 16 (by decide)
  obtain ⟨F,hF,hGauss⟩ := exists_measure_crossoverCompactGaussianStepLog_norm_far_le k 16 (by decide)
  let u n := Real.sqrt (Real.sqrt (Real.sqrt (t n)))
  let r n := (u n)^3
  have hu (n : ℕ) : 0<u n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (ht n)))
  have hr (n : ℕ) : 0<r n := pow_pos (hu n) _
  have hRoot : Tendsto u atTop (𝓝 0) := by simpa only [u,Real.sqrt_zero] using hT.sqrt.sqrt.sqrt
  have hR : Tendsto r atTop (𝓝 0) := by simpa only [r,zero_pow (by decide : (3:ℕ)≠0)] using hRoot.pow 3
  have hU₄ (n : ℕ) : (u n)^4=Real.sqrt (t n) := by
    dsimp only [u]
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hU₈ (n : ℕ) : (u n)^8=t n := by
    rw [show (8:ℕ)=4*2 by decide,pow_mul,hU₄ n,Real.sq_sqrt (ht n).le]
  have hRatio (n : ℕ) (a : ℝ) : (a*Real.sqrt (t n)/r n)^16=a^16*(t n)^2 := by
    have h : a*Real.sqrt (t n)/r n=a*u n := by
      rw [← hU₄ n]
      apply (div_eq_iff (hr n).ne').mpr
      dsimp only [r]
      ring
    rw [h,mul_pow,show (16:ℕ)=8*2 by decide,pow_mul (u n),hU₈ n]
  let H n := crossoverCompactGaussianStepLog (k:=k) (t n)
  let μ n := Measure.pi (fun _ : Fin (L n) ↦ C n)
  let M n := {p : G×X | p.1≠E n p.2}
  let S n := {p : G×X | ‖ζ p.1‖<r n ∧ ‖H n p.2‖<r n}
  let Bad n := {x : Fin (L n)→G×X | ∃ i,x i∉S n}
  have hE (n : ℕ) : Measurable (E n) := (continuous_ginibreHermitianCoordinateExp.comp
    (continuous_crossoverCompactHeatCoordinates (t n))).measurable
  have hC (n : ℕ) : IsProbabilityMeasure (C n) := by
    have h : IsProbabilityMeasure ((C n).map Prod.fst) := h₁ n ▸
      isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp h
  have hM (n : ℕ) : MeasurableSet (M n) :=
    (measurableSet_eq_fun measurable_fst ((hE n).comp measurable_snd)).compl
  have hH (n : ℕ) : Measurable (H n) := (continuous_crossoverCompactGaussianStepLog (t n)).measurable
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_lt ((hNorm.comp hζ).comp measurable_fst) measurable_const).inter
      (measurableSet_lt ((hNorm.comp (hH n)).comp measurable_snd) measurable_const)
  have hCnt : ∀ᶠ n in atTop,(L n:ℝ≥0∞)*C n (M n)≤ENNReal.ofReal (K*A) := by
    filter_upwards [hAL,hRate] with n hn hmn
    refine (mul_le_mul' le_rfl hmn).trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = K*((L n:ℝ)*t n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn hK.le
  let P := (4*(k:ℝ)/9)*(12/δ^2)^3
  let V n := (P*B+1)*u n
  have hP : 0≤P := by unfold P; positivity
  have hV (n : ℕ) : 0<V n := mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg hP hB.le) zero_lt_one) (hu n)
  have hVT : Tendsto V atTop (𝓝 0) := by simpa only [V,mul_zero] using hRoot.const_mul (P*B+1)
  intro ε hε
  have hCount := tendsto_measure_finiteProductMismatchCount_scaled C hC M hM L hCnt V hV hVT hε
  let J n := {x : Fin (L n)→G×X | ε≤V n*(finiteProductMismatchCount (M n) x:ℝ)}
  have hBad : Tendsto (fun n ↦ μ n (Bad n)) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n ↦ ENNReal.ofReal ((D^16+F^16)*A*t n)) atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hT.const_mul ((D^16+F^16)*A))
      simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hAL,hT.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn ht₁
    let : IsProbabilityMeasure (C n) := hC n
    have hStep₁ : C n {p : G×X | r n≤‖ζ p.1‖}≤ENNReal.ofReal (D^16*(t n)^2) := by
      have h := measure_crossoverCompactHeatLog_norm_far_le 16 (by decide)
        hD.le (hr n) (hHeat (t n) (ht n) ht₁.le).2.2
      rw [hRatio n D] at h
      have hSet : MeasurableSet {v : G | r n≤‖ζ v‖} := measurableSet_le measurable_const (hNorm.comp hζ)
      change η n {v : G | r n≤‖ζ v‖}≤_ at h
      have hm : (C n).map Prod.fst=η n := h₁ n
      rwa [← hm,Measure.map_apply measurable_fst hSet] at h
    have hStep₂ : C n {p : G×X | r n≤‖H n p.2‖}≤ENNReal.ofReal (F^16*(t n)^2) := by
      have h := hGauss (ht n) (hr n)
      rw [hRatio n F] at h
      have hSet : MeasurableSet {v : X | r n≤‖H n v‖} := measurableSet_le measurable_const (hNorm.comp (hH n))
      rwa [← h₂ n,Measure.map_apply measurable_snd hSet] at h
    have hStep : C n (S n)ᶜ≤ENNReal.ofReal ((D^16+F^16)*(t n)^2) := by
      have hSub : (S n)ᶜ⊆{p : G×X | r n≤‖ζ p.1‖}∪{p : G×X | r n≤‖H n p.2‖} := by
        intro p hp
        change ¬(‖ζ p.1‖<r n ∧ ‖H n p.2‖<r n) at hp
        simpa only [mem_union,mem_ofPred_eq,not_lt] using not_and_or.mp hp
      refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hStep₁ hStep₂).trans_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
    have h := measure_ginibreBridge_any_exit_le (μ n) (C n) (D:=1) (fun i ↦ by
      rw [(measurePreserving_eval (fun _ : Fin (L n) ↦ C n) i).map_eq,one_smul]) (hS n)
    rw [Fintype.card_fin,mul_one] at h
    refine h.trans ((mul_le_mul' le_rfl hStep).trans ?_)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (D^16+F^16)*((L n:ℝ)*t n)*t n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (ht n).le
  have hLim := hBad.add hCount
  rw [zero_add] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hBulk,hR.eventually_lt_const hρ] with n hBn hrρ
  obtain ⟨hL,hq,hBq,hW,hWB⟩ := hBn
  refine (measure_mono ?_).trans (measure_union_le (Bad n) (J n))
  intro x hx
  by_cases hOut : x∈Bad n
  · exact Or.inl hOut
  right
  let z := ζ ∘ Prod.fst ∘ x
  let w := H n ∘ Prod.snd ∘ x
  have hAt (i : Fin (L n)) : x i∈S n := by by_contra hi; exact hOut ⟨i,hi⟩
  have hCard : (Finset.univ.filter fun i ↦ z i≠w i).card≤finiteProductMismatchCount (M n) x := by
    have hImp (i : Fin (L n)) (hi : z i≠w i) : x i∈M n := by
      change (x i).1≠E n (x i).2
      intro he
      have hw : ‖H n (x i).2‖≤ρ := (hAt i).2.le.trans hrρ.le
      apply hi
      change ζ (x i).1=H n (x i).2
      rw [he]
      exact hRead (t n) (x i).2 hw
    simp only [finiteProductMismatchCount,Finset.card_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : z i≠w i
    · simp [hi,hImp i hi]
    · simp [hi]
  have hz (i : Fin (L n)) : ‖z i‖≤r n := (hAt i).1.le
  have hw (i : Fin (L n)) : ‖w i‖≤r n := (hAt i).2.le
  have hBound := abs_sum_ginibreAngularLogCubic_sub_filtered_le_mismatches
    (k:=k) (L:=L n) (R:=r n) (finRotate (L n)).symm hq hδ hδ' hBq hL z w hz hw
  change ε≤|crossoverCompactLinearCubicPhase (q n) (W n) z-
    crossoverCompactLinearCubicPhase (q n) (W n) w| at hx
  unfold crossoverCompactLinearCubicPhase at hx
  dsimp only at hx hBound
  rw [← mul_sub,abs_mul,abs_of_nonneg hW] at hx
  have hR3 : (r n)^3=t n*u n := by
    calc
      _ = (u n)^8*u n := by dsimp only [r]; ring
      _ = _ := by rw [hU₈ n]
  change ε≤V n*(finiteProductMismatchCount (M n) x:ℝ)
  have hCard' : ((Finset.univ.filter fun i ↦ z i≠w i).card:ℝ)≤
      (finiteProductMismatchCount (M n) x:ℝ) := by exact_mod_cast hCard
  calc
    _ ≤ W n*(P*(r n)^3*((Finset.univ.filter fun i ↦ z i≠w i).card:ℝ)) :=
      hx.trans (mul_le_mul_of_nonneg_left hBound hW)
    _ ≤ W n*(P*(r n)^3*(finiteProductMismatchCount (M n) x:ℝ)) := by gcongr
    _ = (P*(W n*t n))*u n*(finiteProductMismatchCount (M n) x:ℝ) := by rw [hR3]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hWB hP).trans
        (le_add_of_nonneg_right zero_le_one)) (hu n).le

end NHBandPoisson
