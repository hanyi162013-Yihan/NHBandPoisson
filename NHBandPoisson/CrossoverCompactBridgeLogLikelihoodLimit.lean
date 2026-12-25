module

public import NHBandPoisson.CrossoverCompactBridgeChartError
public import NHBandPoisson.CrossoverCompactBridgeHaarJacobianLimit
public import NHBandPoisson.CrossoverCompactBridgeHeatLogLimit
public import NHBandPoisson.CrossoverCompactBridgeLinearRealLimit
public import NHBandPoisson.CrossoverCompactBridgePhysicalVariation

/-! The real compact log likelihood and imaginary phase are resolved
on the same actual compact heat bridge chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

def crossoverCompactHaarJacobianLimitConstant (k : ℕ) (T q : ℝ) : ℝ :=
  let a := ginibreAngularIncrementWeight q
  let b := 1-a
  (b^2-1)*(T*((b⁻¹)^2/(1-(-a/b)^2)*(-2*crossoverCompactHeatTimeCoefficient k)))

def crossoverCompactLogAmplitudeLimit (k : ℕ) (T S q : ℝ) : ℝ :=
  crossoverCompactLinearActionRealLimit k T S q-crossoverCompactHaarJacobianLimitConstant k T q-
    2*T*crossoverCompactHeatTimeCoefficient k

def crossoverCompactChartLogAmplitude {k l : ℕ} (t W q : ℝ)
    (X : V[k,l]) (ζ : Fin (l+1)→M[k]) (u : Fin (l+1)→G[k]) : ℝ :=
  let p := (finRotate (l+1)).symm
  (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix X)).re+
    (∑ i,ginibreHilbertSchmidtSq (ζ i))/(2*t)-crossoverCompactHaarJacobianLog q X-
    ∑ i,ginibreAngularHeatLogRatio k t (ζ i) (u i)

set_option maxHeartbeats 17000000 in
theorem exists_tendsto_crossoverCompactBridge_logLikelihood_on_radius
    (k : ℕ) (hk : 0<k) {T S qMax q₀ : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    {RMax : ℝ} (hRMax : 0<RMax)
    (L : ℕ→ℕ) (t W q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0≤W n)
    (hTime : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T)) (hL : Tendsto L atTop atTop)
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hHeatScale : ∀ n,W n*(1-q n)/3=(2*t n)⁻¹)
    (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax) (hq₀ : q₀∈Icc (0:ℝ) qMax) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ Measurable ζ ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧
      ∃ X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n],
        (∀ n,Measurable (X n)) ∧
        (∀ n (x : Fin (l n+1)→G[k]),
          let p := (finRotate (l n+1)).symm
          let a := ginibreAngularIncrementWeight (q n)
          ginibreCyclicCoordinateTransfer p a (1-a) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
        (∀ n (x : Fin (l n+1)→G[k]) i,‖ginibreCyclicCoordinateMatrix (X n x) i‖≤RMax) ∧
        (∀ n (x : Fin (l n+1)→G[k]),
          let p := (finRotate (l n+1)).symm
          let a := ginibreAngularIncrementWeight (q n)
          ginibreCyclicIncrementTransfer p a (1-a) (ginibreCyclicCoordinateMatrix (X n x))=ζ ∘ x) ∧
        ∃ m A : ℝ,0<m ∧ m<1 ∧ 0<A ∧
        (∀ n (x : Fin (l n+1)→G[k]) i,
          ‖ginibreCyclicCoordinateMatrix (X n x) i‖≤
            A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (x j)‖) i) ∧
        (CrossoverTendstoInProbability ν
          (fun n x ↦ crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n x) (ζ ∘ x) x)
          (crossoverCompactLogAmplitudeLimit k T S q₀)) ∧
        CrossoverTendstoInProbability ν (fun n x ↦
          let p := (finRotate (l n+1)).symm
          let a := ginibreAngularIncrementWeight (q n)
          let Y := ginibreCyclicLinearFilterInverse p a (1-a) (l n+1) (ζ ∘ x)
          (ginibreCyclicOrdinaryAngularAction p (W n) (q n) (ginibreCyclicCoordinateMatrix (X n x))).im-
            crossoverCompactLinearActionPhase p (W n) Y) 0 := by
  intro l ν
  have hl : Tendsto l atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hL
    dsimp only [l]
    omega
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    refine hTime.congr fun n ↦ ?_
    dsimp only [l]
    push_cast
    ring
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  obtain ⟨ε,ζ,hε,hζ,hHerm,hLog,hZero,X,hXM,hTr,hBound,hPhysical,m,A,hm₀,hm,hA,hMem,hHaar⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_haarJacobianLog_on_radius
      k hk hT hqMax₀ hqMax₁ hRMax l t q ht ht₀ hTime' hl hq hRange hq₀
  refine ⟨ε,ζ,hε,hζ,hHerm,hLog,hZero,X,hXM,hTr,hBound,hPhysical,m,A,hm₀,hm,hA,hMem,?_⟩
  let p n := (finRotate (l n+1)).symm
  let a n := ginibreAngularIncrementWeight (q n)
  let Ψ n := ginibreCyclicLinearFilterInverse (E:=M[k]) (p n) (a n) (1-a n) (l n+1)
  let Y n (z : Fin (l n+1)→M[k]) := Ψ n z
  let Q n (z : Fin (l n+1)→M[k]) := Ψ n (crossoverCompactFilteredCommutator (p n) (a n) (1-a n) (Y n z))
  let D n (z : Fin (l n+1)→M[k]) (i : Fin (l n+1)) :=
    crossoverAngularMixedCubicVariation (Y n z (p n i)) (Y n z i) (-(Q n z (p n i))) (-(Q n z i))
  let V n (x : Fin (l n+1)→G[k]) := crossoverCompactInverseVariationAction (p n) (W n) (Y n (ζ ∘ x)) (Q n (ζ ∘ x))
  let ξ n (x : Fin (l n+1)→G[k]) := ginibreCyclicCoordinateMatrix (X n x)
  let E n (x : Fin (l n+1)→G[k]) := crossoverCompactChartActionRemainder (W n) (q n) (ξ n x) (ζ ∘ x)
  obtain ⟨εV,ζV,hεV,_,_,_,_,hLogV,_,_,hMomV,hV⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_physicalVariation
      k hk zero_lt_one zero_lt_one hT hqMax₁ l t W q ht ht₀ hTime' hl hWidth hq hRange hq₀
  obtain ⟨C,hC,hMom₄₀⟩ := hMomV 40 (by decide)
  have hMaxV := tendsto_measureReal_crossoverCompactBridge_maxLog_of_moments
    k hT l t ht ht₀ hTime' hl ζV hC.le hMom₄₀
  let Bad n : Set (Fin (l n+1)→G[k]) := {x | ∃ i,min ε εV≤ginibreAngularStepEnergy (x i)}
  have hExit := tendsto_measureReal_crossoverCompactBridge_exit_zero k hT
    (lt_min hε hεV) l t ht ht₀ hTime' hl
  have hMax : Tendsto (fun n ↦ (ν n).real
      {x | ∃ i,crossoverCompactMovingLogRadius (t n)<‖ζ (x i)‖}) atTop (𝓝 0) := by
    have h := hExit.add hMaxV
    rw [add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h
    refine Eventually.of_forall fun n ↦ (measureReal_mono (μ:=ν n) ?_ (measure_ne_top _ _)).trans
      (measureReal_union_le (Bad n) _)
    rintro x ⟨i,hi⟩
    rcases em (x∈Bad n) with hb | hb
    · exact Or.inl hb
    · have hSmall : ginibreAngularStepEnergy (x i)<min ε εV := lt_of_not_ge fun hn ↦ hb ⟨i,hn⟩
      have hSame := (hLog _ (hSmall.trans_le (min_le_left _ _))).1.trans
        (hLogV _ (hSmall.trans_le (min_le_right _ _))).1.symm
      exact Or.inr ⟨i, by simpa only [hSame] using hi⟩
  have hE := tendsto_measureReal_crossoverCompactBridge_chartActionRemainder k hk hT hqMax₀ hqMax₁
    l t W q ht ht₀ hW hTime' hWidth hRange ζ hHerm X hTr hm₀.le hm hA hMem hMax
  have hEre : CrossoverTendstoInProbability ν (fun n x ↦ (E n x).re) 0 := by
    intro e he
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hE e he)
    exact Eventually.of_forall fun n ↦ measureReal_mono (μ:=ν n)
      (fun x hx ↦ (show e < |(E n x).re-0| from hx).trans_le
        (by simpa only [sub_zero] using Complex.abs_re_le_norm (E n x))) (measure_ne_top _ _)
  have hEim : CrossoverTendstoInProbability ν (fun n x ↦ (E n x).im) 0 := by
    intro e he
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hE e he)
    exact Eventually.of_forall fun n ↦ measureReal_mono (μ:=ν n)
      (fun x hx ↦ (show e < |(E n x).im-0| from hx).trans_le
        (by simpa only [sub_zero] using Complex.abs_im_le_norm (E n x))) (measure_ne_top _ _)
  have hV' (F : ℂ→L[ℝ]ℝ) : CrossoverTendstoInProbability ν
      (fun n x ↦ W n*(∑ i,F (D n (ζ ∘ x) i))) 0 := by
    have h : CrossoverTendstoInProbability ν (fun n x ↦ W n*(∑ i,F (D n (ζV ∘ x) i))) 0 :=
      fun e he ↦ by simpa only [sub_zero] using hV F e he
    exact CrossoverTendstoInProbability.compactLog_congr k hT l t ht ht₀ hTime' hl hεV hε
      ζV ζ (fun u hu ↦ (hLogV u hu).1) (fun u hu ↦ (hLog u hu).1)
      (fun n z _ ↦ W n*∑ i,F (D n z i)) h
  have hVre : CrossoverTendstoInProbability ν (fun n x ↦ (V n x).re) 0 := by
    refine (hV' ((-1/54:ℝ) • Complex.imCLM)).congr fun n x ↦ ?_
    change W n*(∑ i,(-1/54:ℝ)*(D n (ζ ∘ x) i).im)=_
    change _=((W n:ℂ)*(Complex.I/54)*(∑ i,D n (ζ ∘ x) i)).re
    rw [show Complex.I/54=Complex.I*((1/54:ℝ):ℂ) by norm_num [Complex.ofReal_div]; ring]
    simp only [mul_assoc,Complex.re_ofReal_mul,Complex.I_mul_re,Complex.re_ofReal_mul,
      ← Finset.mul_sum]
    norm_num
  have hVim : CrossoverTendstoInProbability ν (fun n x ↦ (V n x).im) 0 := by
    refine (hV' ((1/54:ℝ) • Complex.reCLM)).congr fun n x ↦ ?_
    change W n*(∑ i,(1/54:ℝ)*(D n (ζ ∘ x) i).re)=_
    change _=((W n:ℂ)*(Complex.I/54)*(∑ i,D n (ζ ∘ x) i)).im
    rw [show Complex.I/54=Complex.I*((1/54:ℝ):ℂ) by norm_num [Complex.ofReal_div]; ring]
    simp only [mul_assoc,Complex.im_ofReal_mul,Complex.I_mul_im,Complex.re_ofReal_mul,Complex.re_sum,
      ← Finset.mul_sum]
  have hφ := hEim.add hVim
  rw [add_zero] at hφ
  refine ⟨?_,hφ.congr fun n x ↦ ?_⟩
  · let H n (x : Fin (l n+1)→G[k]) := crossoverCompactHaarJacobianLog (q n) (X n x)
    let B n (z : Fin (l n+1)→M[k]) (x : Fin (l n+1)→G[k]) :=
      ∑ i,ginibreAngularHeatLogRatio k (t n) (z i) (x i)
    let R n (x : Fin (l n+1)→G[k]) := crossoverCompactLinearActionRealCorrection (p n) (W n) (q n) (Y n (ζ ∘ x))
    have hH : CrossoverTendstoInProbability ν H (crossoverCompactHaarJacobianLimitConstant k T q₀) := hHaar
    have hR : CrossoverTendstoInProbability ν R (crossoverCompactLinearActionRealLimit k T S q₀) :=
      tendsto_crossoverCompactBridge_linearActionRealCorrection k hk hT hqMax₀ hqMax₁ l t W q
        ht ht₀ hTime' hl hWidth hq hRange hq₀ ζ hε (fun u hu ↦ (hLog u hu).1)
    obtain ⟨εB,ζB,hεB,_,_,_,_,hLogB,_,_,hB⟩ :=
      exists_tendsto_measureReal_crossoverCompactBridgeHeatLogRatio k hk zero_lt_one zero_lt_one
        hT L t ht ht₀ hTime
    have hB' := CrossoverTendstoInProbability.compactLog_congr k hT l t ht ht₀ hTime' hl hεB hε
      ζB ζ (fun u hu ↦ (hLogB u hu).1) (fun u hu ↦ (hLog u hu).1) B hB
    have h := ((((hR.add hEre).add hVre).sub hH).sub hB')
    simp only [add_zero] at h
    refine h.congr fun n x ↦ ?_
    dsimp only [R,E,V,H,B,ξ,crossoverCompactChartActionRemainder,crossoverCompactChartLogAmplitude]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im]
    have hScale := hHeatScale n
    dsimp only [p,a,Ψ,Y,Q]
    simp only [neg_mul,div_eq_mul_inv,neg_zero,add_zero] at hScale ⊢
    rw [show W n*(1-q n)*3⁻¹=(2*t n)⁻¹ from hScale]
    ring
  · dsimp only [E,V,ξ,crossoverCompactChartActionRemainder]
    simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re,
      zero_add]
    dsimp only [p,a,Ψ,Y,Q]
    abel

theorem exists_tendsto_crossoverCompactBridge_logLikelihood
    (k : ℕ) (hk : 0<k) {T S qMax q₀ : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (L : ℕ→ℕ) (t W q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0≤W n)
    (hTime : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T)) (hL : Tendsto L atTop atTop)
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hHeatScale : ∀ n,W n*(1-q n)/3=(2*t n)⁻¹)
    (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax) (hq₀ : q₀∈Icc (0:ℝ) qMax) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ Measurable ζ ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧
      ∃ X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n],
        (∀ n,Measurable (X n)) ∧
        (∀ n (x : Fin (l n+1)→G[k]),
          let p := (finRotate (l n+1)).symm
          let a := ginibreAngularIncrementWeight (q n)
          ginibreCyclicCoordinateTransfer p a (1-a) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
        ∃ m A : ℝ,0<m ∧ m<1 ∧ 0<A ∧
        (∀ n (x : Fin (l n+1)→G[k]) i,
          ‖ginibreCyclicCoordinateMatrix (X n x) i‖≤
            A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (x j)‖) i) ∧
        (CrossoverTendstoInProbability ν
          (fun n x ↦ crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n x) (ζ ∘ x) x)
          (crossoverCompactLogAmplitudeLimit k T S q₀)) ∧
        CrossoverTendstoInProbability ν (fun n x ↦
          let p := (finRotate (l n+1)).symm
          let a := ginibreAngularIncrementWeight (q n)
          let Y := ginibreCyclicLinearFilterInverse p a (1-a) (l n+1) (ζ ∘ x)
          (ginibreCyclicOrdinaryAngularAction p (W n) (q n) (ginibreCyclicCoordinateMatrix (X n x))).im-
            crossoverCompactLinearActionPhase p (W n) Y) 0 := by
  intro l ν
  obtain ⟨ε,ζ,hε,hζ,hHerm,hLog,hZero,X,hX,hTr,_,_,m,A,hm₀,hm,hA,hMem,hLimits⟩ :=
    exists_tendsto_crossoverCompactBridge_logLikelihood_on_radius k hk hT hqMax₀ hqMax₁ zero_lt_one
      L t W q ht ht₀ hW hTime hL hWidth hHeatScale hq hRange hq₀
  exact ⟨ε,ζ,hε,hζ,hHerm,hLog,hZero,X,hX,hTr,m,A,hm₀,hm,hA,hMem,hLimits⟩

end NHBandPoisson
