module

public import NHBandPoisson.CrossoverCompactBridgeHaarVaryingFilter
public import NHBandPoisson.CrossoverCompactHaarJacobianLog
public import NHBandPoisson.CrossoverCompactBridgeLogEnergy
public import NHBandPoisson.CrossoverProbabilityEnergyTransfer

/-! The nonlinear cyclic chart's compact Haar Jacobian correction
converges in probability along the actual spectral heat bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

set_option maxHeartbeats 11000000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_haarJacobianLog_on_radius
    (k : ℕ) (hk : 0<k) {T qMax q₀ : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    {RMax : ℝ} (hRMax : 0<RMax)
    (l : ℕ→ℕ) (t q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax) (hq₀ : q₀∈Icc (0:ℝ) qMax) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ Measurable ζ ∧
      (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧
      ∃ X : ∀ n,(Fin (l n+1)→G[k])→X[k,l n],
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
        let ν n := ginibreSpectralHeatBridge k (t n) (l n)
        let a₀ := ginibreAngularIncrementWeight q₀
        let b₀ := 1-a₀
        let C := (b₀^2-1)*(T*((b₀⁻¹)^2/(1-(-a₀/b₀)^2)*(-2*crossoverCompactHeatTimeCoefficient k)))
        ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |crossoverCompactHaarJacobianLog (q n) (X n x)-C| })
          atTop (𝓝 0) := by
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k→Fin k→ℂ))
  obtain ⟨R,ρ,K,hR,hρ,hρ₁,hK,n₀,hJac⟩ :=
    exists_abs_crossoverCompactHaarJacobianLog_sub_local_le hk hqMax₀ hqMax₁
  obtain ⟨r,s,m,A,hr,hrRMin,hs,hm₀,hm,hA,hInverse⟩ :=
    exists_ginibreCyclicChartInverseMap k hk hqMax₀ hqMax₁ (lt_min hR hRMax)
  have hrR : r≤R := hrRMin.trans (min_le_left _ _)
  have hrRMax : r≤RMax := hrRMin.trans (min_le_right _ _)
  let p (n : ℕ) : Fin (l n+1) ≃ Fin (l n+1) := (finRotate (l n+1)).symm
  let a n := ginibreAngularIncrementWeight (q n)
  let b n := 1-a n
  let a₀ := ginibreAngularIncrementWeight q₀
  let b₀ := 1-a₀
  have hq₁ : q₀<1 := hq₀.2.trans_lt hqMax₁
  have ha : Tendsto a atTop (𝓝 a₀) := by
    have hDen : 3*(1-q₀)≠0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hq₁.ne')
    have hRatio := (hq.const_add 1).div ((hq.const_sub 1).const_mul 3) hDen
    have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hRatio
    exact (hRoot.const_sub 1).div_const 2
  have hb : Tendsto b atTop (𝓝 b₀) := ha.const_sub 1
  have hβ (n : ℕ) : 1/2≤b n :=
    (ginibreAngularIncrementWeight_contracts (q n) (hRange n).1 ((hRange n).2.trans_lt hqMax₁)).1
  obtain ⟨hβ₀,hα₀⟩ := ginibreAngularIncrementWeight_contracts q₀ hq₀.1 hq₁
  obtain ⟨ε,ζ,hε,_,hζ,_,hHerm,hLog,hZero,hζNorm,hMom,hLin⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_haarPhysicalInverseScore
      k hk zero_lt_one hs hT l t ht ht₀ hTime hl a b ha hb (Eventually.of_forall hβ) hβ₀ hα₀
  let B (n : ℕ) : Set (Fin (l n+1)→M[k]) := {z | ∀ i,(z i).IsHermitian ∧ ‖z i‖≤s}
  choose F hF hFInv using fun n ↦ hInverse (l n) (q n) (hRange n)
  let z n (x : Fin (l n+1)→G[k]) : B n := ⟨ζ ∘ x,fun i ↦ ⟨hHerm (x i),hζNorm (x i)⟩⟩
  let X n (x : Fin (l n+1)→G[k]) : X[k,l n] := F n (z n x)
  have hz (n : ℕ) : Measurable (z n) := by
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)
  have hXM (n : ℕ) : Measurable (X n) := by
    let : OpensMeasurableSpace (Fin (l n+1)→M[k]) :=
      inferInstanceAs (OpensMeasurableSpace (Fin (l n+1)→Fin k→Fin k→ℂ))
    let : OpensMeasurableSpace (B n) := Subtype.opensMeasurableSpace _
    have hF' : Continuous (F n : B n→X[k,l n]) := hF n
    exact hF'.measurable.comp (hz n)
  refine ⟨ε,ζ,hε,hζ,hHerm,hLog,hZero,X,hXM,
    fun n x ↦ (hFInv n (z n x)).2.1,
    fun n x i ↦ ((hFInv n (z n x)).1 i).trans hrRMax,
    fun n x ↦ (hFInv n (z n x)).2.2.2.1,m,A,hm₀,hm,hA,
    fun n x i ↦ (hFInv n (z n x)).2.2.2.2.1 i,?_⟩
  intro ν _ _ C e he
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let rd := ginibreHermitianCoordinateReadout k
  let Y n (x : Fin (l n+1)→G[k]) := ∑ i,crossoverCompactHaarLogQuadratic
    (rd (ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (ζ ∘ x) i))
  let L n (x : Fin (l n+1)→G[k]) := (b n^2-1)*Y n x
  let H n (x : Fin (l n+1)→G[k]) := crossoverCompactHaarJacobianLog (q n) (X n x)
  have hL : ∀ d>0,Tendsto (fun n ↦ (ν n).real {x | d < |L n x-C| }) atTop (𝓝 0) :=
    fun d hd ↦ tendsto_measureReal_abs_mul_of_const_tendsto ν Y _
      ((hb.pow 2).sub_const 1) hLin hd
  obtain ⟨D,hD,hWeights⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  obtain ⟨J,hJ,hTaylor⟩ := exists_abs_sum_crossoverCompactHaarPowerLog_sub_linear_le
    (k:=k) hm₀.le hm hA hD
  obtain ⟨A₂,hA₂,hMom₂⟩ := hMom 2 (by decide)
  obtain ⟨U,hU,hEnergy⟩ := exists_eventually_integral_crossoverCompactBridge_logPower_le
    k hT l t ht ht₀ hTime hl ζ (show 0<(2:ℕ) by decide) hA₂.le hMom₂
  obtain ⟨A₄₀,hA₄₀,hMom₄₀⟩ := hMom 40 (by decide)
  let Bad n : Set (Fin (l n+1)→G[k]) :=
    {x | ∃ i,crossoverCompactMovingLogRadius (t n)<‖ζ (x i)‖}
  let E n (x : Fin (l n+1)→G[k]) := ∑ i,‖ζ (x i)‖^2
  let d n := K*ρ^(l n+1)+J*(l n+1:ℝ)*(crossoverCompactMovingLogRadius (t n))^3
  have hBad : Tendsto (fun n ↦ (ν n).real (Bad n)) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverCompactBridge_maxLog_of_moments k hT l t ht ht₀ hTime hl ζ hA₄₀.le hMom₄₀
  have hE : ∀ᶠ n in atTop,Integrable (E n) (ν n) ∧ (∫ x,E n x ∂ν n)≤U*(T+1) := by
    filter_upwards [hEnergy,hTime.eventually_le_const (show T<T+1 by linarith)] with n hn hTot
    refine ⟨hn.1,hn.2.trans ?_⟩
    rw [Real.sq_sqrt (ht n).le,mul_assoc]
    exact mul_le_mul_of_nonneg_left hTot hU
  have hδ : Tendsto d atTop (𝓝 0) := by
    have hPow := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).comp
      ((tendsto_add_atTop_nat 1).comp hl)).const_mul K
    have hTime' : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)*t n) atTop (𝓝 T) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hTime
    have hCube := (tendsto_crossoverCompactMovingLogRadius_cube_zero (fun n ↦ l n+1) t ht ht₀ hTime').const_mul J
    simpa only [d,Function.comp_def,Nat.cast_add,Nat.cast_one,mul_assoc,mul_zero,add_zero] using hPow.add hCube
  exact tendsto_measureReal_abs_of_energy_error ν H L E Bad (by positivity) d hδ hBad
    (fun n x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hE hL (by
      intro u hu
      obtain ⟨v,hv,hTaylor'⟩ := hTaylor u hu
      filter_upwards [hl.eventually_ge_atTop n₀,
        (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).eventually_le_const hv]
        with n hn hSmall x hx
      let ξ := ginibreCyclicCoordinateMatrix (X n x)
      let v₀ := crossoverCompactMovingLogRadius (t n)
      let Z := ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (ζ ∘ x)
      let S := ∑ i,crossoverCompactHaarPowerLog (b n) (rd (ξ i))
      have hζ₀ (i : Fin (l n+1)) : ‖ζ (x i)‖≤v₀ := le_of_not_gt fun hi ↦ hx ⟨i,hi⟩
      have hInv := hFInv n (z n x)
      have hDomain : X n x∈ginibreCyclicTransferDomain R :=
        fun i ↦ (hInv.1 i).trans hrR
      have hFeedback : |H n x-S|≤K*ρ^(l n+1) := hJac (l n) hn (q n) (hRange n) (X n x) hDomain
      have hMain : |S-L n x|≤u*E n x+J*(l n+1:ℝ)*v₀^3 := by
        have h := hTaylor' (p n) (ζ ∘ x) ξ Z (b n) v₀ (hWeights (q n) (hRange n)).2
          (crossoverCompactMovingLogRadius_pos (ht n)).le hSmall hζ₀ hInv.2.2.2.2.1 hInv.2.2.2.2.2
        simpa only [S,L,Y,Z,ξ,rd,E,Function.comp_apply,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h
      have hEq : H n x-L n x=(H n x-S)+(S-L n x) := by ring
      rw [hEq]
      exact ((abs_add_le _ _).trans (add_le_add hFeedback hMain)).trans_eq (by dsimp only [d,v₀]; ring)) he

theorem exists_tendsto_measureReal_crossoverCompactBridge_haarJacobianLog
    (k : ℕ) (hk : 0<k) {T qMax q₀ : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (l : ℕ→ℕ) (t q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax) (hq₀ : q₀∈Icc (0:ℝ) qMax) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ Measurable ζ ∧
      (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧
      ∃ X : ∀ n,(Fin (l n+1)→G[k])→X[k,l n],
        (∀ n,Measurable (X n)) ∧
        (∀ n (x : Fin (l n+1)→G[k]),
          let p := (finRotate (l n+1)).symm
          let a := ginibreAngularIncrementWeight (q n)
          ginibreCyclicCoordinateTransfer p a (1-a) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
        ∃ m A : ℝ,0<m ∧ m<1 ∧ 0<A ∧
        (∀ n (x : Fin (l n+1)→G[k]) i,
          ‖ginibreCyclicCoordinateMatrix (X n x) i‖≤
            A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (x j)‖) i) ∧
        let ν n := ginibreSpectralHeatBridge k (t n) (l n)
        let a₀ := ginibreAngularIncrementWeight q₀
        let b₀ := 1-a₀
        let C := (b₀^2-1)*(T*((b₀⁻¹)^2/(1-(-a₀/b₀)^2)*(-2*crossoverCompactHeatTimeCoefficient k)))
        ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |crossoverCompactHaarJacobianLog (q n) (X n x)-C| })
          atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hζ,hHerm,hLog,hZero,X,hX,hTr,_,_,m,A,hm₀,hm,hA,hMem,hLimit⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_haarJacobianLog_on_radius
      k hk hT hqMax₀ hqMax₁ zero_lt_one l t q ht ht₀ hTime hl hq hRange hq₀
  exact ⟨ε,ζ,hε,hζ,hHerm,hLog,hZero,X,hX,hTr,m,A,hm₀,hm,hA,hMem,hLimit⟩

end NHBandPoisson
