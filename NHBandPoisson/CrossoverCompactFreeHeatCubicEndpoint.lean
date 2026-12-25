module

public import NHBandPoisson.BoundedVaryingMeanConvergence
public import NHBandPoisson.CrossoverCompactWickScaledEndpoint
public import NHBandPoisson.CrossoverCompactFreeHeatCubicLimit

/-! The full compact linear-filter phase decouples from continuous
endpoint tests under the genuine free unitary heat increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "I[" j "]" => Fin j×Fin j
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

private theorem integral_comp_of_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X→Y} (he : MeasurePreserving e μ ν)
    {f : Y→ℂ} (hf : Measurable f) :
    (∫ x,f (e x) ∂μ)=∫ y,f y ∂ν := by
  rw [← he.map_eq,integral_map he.aemeasurable hf.aestronglyMeasurable]

theorem compact_covariance_pullback {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure X} {ν : Measure Y} {e : X→Y} (he : MeasurePreserving e μ ν)
    {u : Y→U} (hu : Measurable u) {s : Y→ℂ} (hs : Measurable s) (g : C(U,ℂ)) :
    (∫ x,s (e x)*g (u (e x)) ∂μ)-(∫ x,s (e x) ∂μ)*(∫ x,g (u (e x)) ∂μ)=
      (∫ y,s y*g (u y) ∂ν)-(∫ y,s y ∂ν)*(∫ y,g (u y) ∂ν) := by
  have hg : Measurable (fun y ↦ g (u y)) := g.continuous.measurable.comp hu
  have hsg : Measurable (fun y ↦ s y*g (u y)) := hs.mul hg
  rw [integral_comp_of_measurePreserving he hsg,integral_comp_of_measurePreserving he hs,
    integral_comp_of_measurePreserving he hg]

set_option maxHeartbeats 26000000 in
theorem exists_tendsto_integral_crossoverCompactFreeHeatCubicReadout_sub_zero {Y : Type*}
    [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (k : ℕ) (hk : 0<k)
    {δ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (q : ℕ→ℝ)
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (R : ∀ n,(Fin (L n)→ComplexUnitary (Fin k))→Y)
    (hR : ∀ n,Measurable (R n))
    (hRdist : ∀ (n : ℕ) (x y : Fin (L n)→ComplexUnitary (Fin k)) (e : ℝ),0<e →
      (∀ j : Fin (L n+1),
        let u := ginibreOrderedFinProduct (x ∘ Fin.castLE (show j.val≤L n by omega))
        let v := ginibreOrderedFinProduct (y ∘ Fin.castLE (show j.val≤L n by omega))
        ginibreUnitaryChordalLength (u⁻¹*v)<e) → dist (R n x) (R n y)<e)
    (hGaussian : ∀ A : ℝ, (∀ᶠ n in atTop,(L n:ℝ)*t n≤A) →
      ∀ (b : ℕ→ℝ) (b₀ : ℝ), Tendsto b atTop (𝓝 b₀) → ∀ g : C(Y,ℂ),
        let γ n := Measure.pi (fun _ : Fin (L n)×I[k] ↦ gaussianReal 0 1)
        let S n := crossoverCompactWickScore (crossoverCompactHermitianBasis k)
          (crossoverScalarARWeight (q n) (L n)) (L n)
        let z n (x : Fin (L n)×I[k]→ℝ) := Complex.exp (Complex.I*(↑(b n*S n x):ℂ))
        let Z n (x : Fin (L n)×I[k]→ℝ) := R n (crossoverGaussianUnitaryStep (t n) x)
        Tendsto (fun n ↦ (∫ x,z n x*g (Z n x) ∂γ n)-
          (∫ x,z n x ∂γ n)*(∫ x,g (Z n x) ∂γ n)) atTop (𝓝 0))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let G := ComplexUnitary (Fin k)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n := Measure.pi (fun _ : Fin (L n) ↦ η n)
    ∃ (ζ : G→M[k]) (εLog : ℝ),
      0<εLog ∧ εLog≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<εLog → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,εLog≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,ginibreMatrixOperatorNorm (ζ u)≤s) ∧
      ∀ (ξ : ℝ) (g : C(Y,ℂ)),
        let F n (x : Fin (L n)→G) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
        let c n (x : Fin (L n)→G) := Complex.exp (Complex.I*(↑(ξ*F n x):ℂ))
        Tendsto (fun n ↦
          (∫ x,c n x*g (R n x) ∂ν n)-
          (∫ x,c n x ∂ν n)*(∫ x,g (R n x) ∂ν n)) atTop (𝓝 0) := by
  intro G η ν
  classical
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let X := I[k]→ℝ
  let γ := Measure.pi (fun _ : I[k] ↦ gaussianReal 0 1)
  obtain ⟨A,hA,B,hB,hAL,hAll⟩ := exists_crossoverCompactCriticalStepBounds
    hδ q hBulk t ht L hL W hW hScale hRatio
  obtain ⟨ζ,C,εLog,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hBound,hC₁,hC₂,hPrefix,hCubic⟩ :=
    exists_crossoverCompactFreeHeatGaussianCubicCoupling k hk hδ hδ' t q W ht hT L A B hA hB
      hAL hAll δLog s hLog hs
  refine ⟨ζ,εLog,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hBound,?_⟩
  intro ξ g F c
  let Ω n := Fin (L n)→G×X
  let μ n := Measure.pi (fun _ : Fin (L n) ↦ C n)
  let ηP (n : ℕ) : IsProbabilityMeasure (η n) := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
  let CP (n : ℕ) : IsProbabilityMeasure (C n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hC₁ n ▸ ηP n)
  let MP (n : ℕ) : IsProbabilityMeasure (μ n) := by let := CP n; infer_instance
  let E n := @ginibreHermitianCoordinateExp k ∘ crossoverCompactHeatCoordinates (t n)
  let A₁ (n : ℕ) (x : Ω n) := R n (Prod.fst ∘ x)
  let A₂ (n : ℕ) (x : Ω n) := R n (E n ∘ Prod.snd ∘ x)
  let F₁ (n : ℕ) (x : Ω n) := F n (Prod.fst ∘ x)
  let F₂ (n : ℕ) (x : Ω n) := crossoverCompactLinearCubicPhase (q n) (W n)
    (crossoverCompactGaussianStepLog (t n) ∘ Prod.snd ∘ x)
  let p (n : ℕ) (x : Ω n) := Complex.exp (Complex.I*(↑(ξ*F₁ n x):ℂ))
  let r (n : ℕ) (x : Ω n) := Complex.exp (Complex.I*(↑(ξ*F₂ n x):ℂ))
  have hE (n : ℕ) : Measurable (E n) :=
    (continuous_ginibreHermitianCoordinateExp.comp (continuous_crossoverCompactHeatCoordinates (t n))).measurable
  have hA₁ (n : ℕ) : Measurable (A₁ n) := (hR n).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hA₂ (n : ℕ) : Measurable (A₂ n) := (hR n).comp
    (measurable_pi_iff.mpr fun i ↦ ((hE n).comp measurable_snd).comp (measurable_pi_apply i))
  have hF (n : ℕ) : Measurable (F n) := (measurable_crossoverCompactLinearCubicPhase _ _).comp
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i))
  have hF₁ (n : ℕ) : Measurable (F₁ n) := (hF n).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hF₂ (n : ℕ) : Measurable (F₂ n) := (measurable_crossoverCompactLinearCubicPhase _ _).comp
    (measurable_pi_iff.mpr fun i ↦ ((continuous_crossoverCompactGaussianStepLog (t n)).measurable.comp
      measurable_snd).comp (measurable_pi_apply i))
  have hExpC : Measurable (fun x : ℝ ↦ Complex.exp (Complex.I*(↑(ξ*x):ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)))
  have hp (n : ℕ) : Measurable (p n) := hExpC.comp (hF₁ n)
  have hr (n : ℕ) : Measurable (r n) := hExpC.comp (hF₂ n)
  have hp₁ (n : ℕ) (x : Ω n) : ‖p n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  have hr₁ (n : ℕ) (x : Ω n) : ‖r n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  have hG : Tendsto (fun n ↦ ∫ x,‖g (A₁ n x)-g (A₂ n x)‖ ∂μ n) atTop (𝓝 0) := by
    apply tendsto_integral_of_bounded_nonnegative_tails_zero μ _
      (fun n ↦ ((g.continuous.measurable.comp (hA₁ n)).sub (g.continuous.measurable.comp (hA₂ n))).norm)
      (2*‖g‖)
    · intro n x
      refine ⟨norm_nonneg _,(norm_sub_le _ _).trans ?_⟩
      exact (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)).trans_eq (two_mul _).symm
    · intro ε hε'
      obtain ⟨e,he,hg⟩ := g.uniform_continuity ε hε'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hPrefix e he)
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
      intro x hx
      have hd : e≤dist (A₁ n x) (A₂ n x) := by
        by_contra! h
        have hh := hg h
        rw [dist_eq_norm] at hh
        exact (not_lt_of_ge hx) hh
      by_contra! h
      apply (not_lt_of_ge hd) (hRdist n (Prod.fst ∘ x) (E n ∘ Prod.snd ∘ x) e he ?_)
      intro j
      exact lt_of_not_ge fun hj ↦ h ⟨j,hj⟩
  have hMark : Tendsto (fun n ↦ ∫ x,‖p n x-r n x‖ ∂μ n) atTop (𝓝 0) := by
    apply tendsto_integral_of_bounded_nonnegative_tails_zero μ _
      (fun n ↦ ((hp n).sub (hr n)).norm) 2
    · exact fun n x ↦ ⟨norm_nonneg _,(norm_sub_le _ _).trans ((add_le_add (hp₁ n x) (hr₁ n x)).trans_eq (by norm_num))⟩
    · intro ε hε'
      let D := 2*|ξ| + 1
      have hD : 0<D := by unfold D; positivity
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hCubic (ε/D) (div_pos hε' hD)) (Eventually.of_forall fun _ ↦ zero_le)
        (Eventually.of_forall fun n ↦ measure_mono ?_)
      intro x hx
      have h := norm_exp_mul_I_sub_le (ξ*F₁ n x) (ξ*F₂ n x)
      have hEq : |ξ*F₁ n x-ξ*F₂ n x|=|ξ| * |F₁ n x-F₂ n x| := by rw [← mul_sub,abs_mul]
      have hh : ‖p n x-r n x‖≤(2*|ξ|)*|F₁ n x-F₂ n x| := by
        simpa only [p,r,mul_comm Complex.I,hEq,mul_assoc] using h
      change ε/D≤|F₁ n x-F₂ n x|
      apply (div_le_iff₀ hD).mpr
      exact hx.trans (hh.trans ((mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans_eq (mul_comm D _)))
  let P n := compactCharacteristicCovarianceCLM (μ n) (hA₁ n) (hp n) (hp₁ n) g
  let Q n := compactCharacteristicCovarianceCLM (μ n) (hA₂ n) (hp n) (hp₁ n) g
  let Rcov n := compactCharacteristicCovarianceCLM (μ n) (hA₂ n) (hr n) (hr₁ n) g
  have hpq : Tendsto (fun n ↦ P n-Q n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hG.const_mul 2
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ norm_compactCharacteristicCovarianceCLM_sub_le_integral
        (μ n) (hA₁ n) (hA₂ n) (hp n) (hp₁ n) g)
  have hqr : Tendsto (fun n ↦ Q n-Rcov n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hMark.const_mul (2*‖g‖)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ norm_compactCharacteristicCovarianceCLM_mark_sub_le_integral
        (μ n) (hA₂ n) (hp n) (hr n) (hp₁ n) (hr₁ n) g)
  let T (n : ℕ) (x : Ω n) : Fin (L n)×I[k]→ℝ := fun y ↦ (x y.1).2 y.2
  let γP n := Measure.pi (fun _ : Fin (L n)×I[k] ↦ gaussianReal 0 1)
  have hPres (n : ℕ) : MeasurePreserving (T n) (μ n) (γP n) := by
    let D : Ω n→Fin (L n)→X := fun x i ↦ (x i).2
    let G₀ := Measure.pi (fun _ : Fin (L n) ↦ γ)
    have hD : MeasurePreserving D (μ n) G₀ :=
      measurePreserving_pi _ _ (fun _ ↦ ⟨measurable_snd,hC₂ n⟩)
    let e := (Equiv.sigmaEquivProd (Fin (L n)) I[k]).symm
    exact ((measurePreserving_entryGroups e (gaussianReal 0 1)).symm (entryGroupsMeasurableEquiv e)).comp hD
  let b n := ξ*Real.sqrt ((L n:ℝ)/W n)
  let B₀ := crossoverCompactHermitianBasis k
  let S n := crossoverCompactWickScore (L:=L n) B₀ (crossoverScalarARWeight (q n) (L n)) (L n)
  let Z n (x : Fin (L n)×I[k]→ℝ) := R n (crossoverGaussianUnitaryStep (t n) x)
  let z n (x : Fin (L n)×I[k]→ℝ) := Complex.exp (Complex.I*(↑(b n*S n x):ℂ))
  have hb : Tendsto b atTop (𝓝 (ξ*Real.sqrt τ)) := hRatio.sqrt.const_mul ξ
  have hz (n : ℕ) : Measurable (z n) := by
    have hS : Measurable (S n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hS.const_mul _)))
  have hZ (n : ℕ) : Measurable (Z n) := (hR n).comp
    (measurable_pi_iff.mpr fun _ ↦ (hE n).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  have hZlim := hGaussian A hAL b _ hb g
  have hRcov : Tendsto Rcov atTop (𝓝 0) := by
    refine hZlim.congr' ?_
    filter_upwards [hScale,hAll] with n hSc hn
    let : NeZero (L n) := ⟨hn.1.ne'⟩
    have hMarkEq (x : Ω n) : r n x=z n (T n x) := by
      have h := crossoverCompactLinearCubicPhase_gaussian_eq_wick (q n) (t n) (W n)
        hn.2.1 (by linarith only [hn.2.2.1,hδ]) (ht n) (hW n) hSc (T n x)
      change F₂ n x=Real.sqrt ((L n:ℝ)/W n)*S n (T n x) at h
      simp only [r,z,h,b,mul_assoc]
    have hProd (x : Ω n) : A₂ n x=Z n (T n x) := rfl
    change (∫ x,z n x*g (Z n x) ∂γP n)-(∫ x,z n x ∂γP n)*(∫ x,g (Z n x) ∂γP n)=Rcov n
    rw [← compact_covariance_pullback (hPres n) (hZ n) (hz n) g]
    simp_rw [← hMarkEq,← hProd]
    rfl
  have hP : Tendsto P atTop (𝓝 0) := by
    have h := (hpq.add hqr).add hRcov
    convert h using 1 <;> simp
  refine hP.congr fun n ↦ ?_
  let D : Ω n→Fin (L n)→G := fun x i ↦ (x i).1
  let : IsProbabilityMeasure (η n) := ηP n
  have hD : MeasurePreserving D (μ n) (ν n) :=
    measurePreserving_pi _ _ (fun _ ↦ ⟨measurable_fst,hC₁ n⟩)
  exact compact_covariance_pullback hD (hR n) (hExpC.comp (hF n)) g

set_option maxHeartbeats 26000000 in
theorem exists_tendsto_integral_crossoverCompactFreeHeatCubicEndpoint_sub_zero (k : ℕ) (hk : 0<k)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let G := ComplexUnitary (Fin k)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n := Measure.pi (fun _ : Fin (L n) ↦ η n)
    ∃ (ζ : G→M[k]) (εLog : ℝ),
      0<εLog ∧ εLog≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<εLog → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,εLog≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,ginibreMatrixOperatorNorm (ζ u)≤s) ∧
      ∀ (ξ : ℝ) (g : C(G,ℂ)),
        let F n (x : Fin (L n)→G) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
        let c n (x : Fin (L n)→G) := Complex.exp (Complex.I*(↑(ξ*F n x):ℂ))
        Tendsto (fun n ↦
          (∫ x,c n x*g (ginibreOrderedFinProduct x) ∂ν n)-
          (∫ x,c n x ∂ν n)*(∫ x,g (ginibreOrderedFinProduct x) ∂ν n)) atTop (𝓝 0) := by
  intro G η ν
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let : PseudoMetricSpace G := PseudoMetricSpace.induced (fun u : G ↦ (u.val : M[k]))
    Matrix.instL2OpNormedAddCommGroup.toPseudoMetricSpace
  refine exists_tendsto_integral_crossoverCompactFreeHeatCubicReadout_sub_zero k hk hδ hδ' q hBulk
    t ht hT L hL W hW hScale hRatio
    (fun _ ↦ ginibreOrderedFinProduct) (fun _ ↦ measurable_ginibreOrderedFinProduct _) ?_ ?_
    δLog s hLog hs
  · intro n x y e he h
    have hh := h (Fin.last (L n))
    change ginibreUnitaryChordalLength ((ginibreOrderedFinProduct x)⁻¹*ginibreOrderedFinProduct y)<e at hh
    rw [ginibreUnitaryChordalLength_inv_mul] at hh
    change dist (ginibreOrderedFinProduct x).val (ginibreOrderedFinProduct y).val<e
    rw [dist_comm,dist_eq_norm]
    exact (l2_norm_le_sqrt_ginibreHilbertSchmidtSq _).trans_lt hh
  · intro A hA b b₀ hb g
    exact tendsto_integral_crossoverCompactWickScaledEndpoint_sub_zero (crossoverCompactHermitianBasis k)
      hδ hδ' h₀ h₀' q hq hBulk L hL t ht hT A hA b hb g

end NHBandPoisson
