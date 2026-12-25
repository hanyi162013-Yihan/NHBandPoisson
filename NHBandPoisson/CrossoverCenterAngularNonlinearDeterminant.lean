module

public import NHBandPoisson.CrossoverCenterAngularHeatDeterminant
public import NHBandPoisson.CrossoverCenterAngularQuadraticStability
public import NHBandPoisson.CrossoverCenterAngularWinding
public import NHBandPoisson.CrossoverSourceCompactChartClosure

/-! The center angular determinant limit holds for the nonlinear
coordinates of the regular compact chart under its heat reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

set_option maxHeartbeats 9100000 in
theorem exists_tendsto_measureReal_crossoverCenterAngularNonlinearDeterminant_withMemoryAndMoments
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    let Ω n := Fin (l n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∃ (ε : ℝ) (ζ : G[k]→M[k]) (X : ∀ n, Ω n→V[k,l n]),
      0<ε ∧ Measurable ζ ∧ (∀ n, Measurable (X n)) ∧
      (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n x, let p := (finRotate (l n+1)).symm
              let a := ginibreAngularIncrementWeight 0
              ginibreCyclicCoordinateTransfer p a (1-a) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      (∃ m A : ℝ, 0≤m ∧ m<1 ∧ 0<A ∧ ∀ n (x : Ω n) i,
        ‖ginibreCyclicCoordinateMatrix (X n x) i‖≤
          A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (x j)‖) i) ∧
      (∀ n (x : Ω n), (∀ i, ginibreAngularStepEnergy (x i)<ε) → ginibreOrderedFinProduct x=1 →
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1) ∧
      (∀ e>0, Tendsto (fun n ↦ (ν n).real {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved
        (ginibreCyclicCoordinateMatrix (X n x))-Complex.exp ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖}) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ (ν n).real {x |
        (∀ i, ginibreAngularStepEnergy (x i)<ε) ∧ ginibreOrderedFinProduct x=1 ∧
        ∃ hw : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1,
          e<‖crossoverCenterAngularDeterminant (ginibreCyclicCoordinateMatrix (X n x))-
            (-1:ℂ)^((k:ℤ)*crossoverSourceCircleLoopWinding
              (crossoverSourceCompactDecodedTraceLoop (X n x) hw))*Complex.exp ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖}) atTop (𝓝 0)) ∧
      (∃ B : ℝ, 0≤B ∧ ∀ᶠ n in atTop,
        Integrable (fun x : Ω n ↦ ∑ i,‖ζ (x i)‖^2) (ν n) ∧
          (∫ x : Ω n,∑ i,‖ζ (x i)‖^2 ∂ν n)≤B) ∧
      (∃ R : ℕ→ℝ, (∀ n,0≤R n) ∧ Tendsto R atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (l n+1:ℝ)*(R n)^3) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (ν n).real
          {x | ∃ i, R n<ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (X n x) i)}) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ (ν n).real {x | e<‖crossoverCenterAngularQuadraticCoefficient
        (ginibreCyclicCoordinateMatrix (X n x))-((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖}) atTop (𝓝 0)) := by
  intro Ω ν
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  obtain ⟨R,hR,hClosure⟩ := exists_crossoverSourceCompactChart_closure k (qMax:=0) le_rfl zero_lt_one
  obtain ⟨r,s,m,A,hr,hrR,hs,hm₀,hm,hA,hChart⟩ :=
    exists_ginibreCyclicChartInverseMap k hk (qMax:=0) le_rfl zero_lt_one hR
  obtain ⟨ε,ζ,hε,_,hζ,_,hHerm,hLog,_,hNorm,hMom,hI,hQ⟩ :=
    exists_integrable_tendsto_integral_norm_crossoverCenterAngularHeatQuadratic
      k hk zero_lt_one hs hT l t ht ht₀ hTime hl
  have hZero : (0:ℝ)∈Icc 0 0 := ⟨le_rfl,le_rfl⟩
  choose X₀ hX₀ hInv using fun n ↦ hChart (l n) 0 hZero
  let B n : Set (Fin (l n+1)→M[k]) := {z | ∀ i, (z i).IsHermitian ∧ ‖z i‖≤s}
  let z n (x : Ω n) : B n := ⟨ζ ∘ x,fun i ↦ ⟨hHerm (x i),hNorm (x i)⟩⟩
  let X n (x : Ω n) := X₀ n (z n x)
  have hX (n : ℕ) : Measurable (X n) := by
    let : OpensMeasurableSpace (Fin (l n+1)→M[k]) := inferInstanceAs (OpensMeasurableSpace (Fin (l n+1)→Fin k→Fin k→ℂ))
    let : OpensMeasurableSpace (B n) := Subtype.opensMeasurableSpace _
    exact (hX₀ n).measurable.comp ((measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)).subtype_mk)
  let ξ n (x : Ω n) := ginibreCyclicCoordinateMatrix (X n x)
  let a := ginibreAngularIncrementWeight 0
  let p n := (finRotate (l n+1)).symm
  let Y n (x : Ω n) := ginibreCyclicLinearFilterInverse (p n) a (1-a) (l n+1) (ζ ∘ x)
  have hTransfer (n : ℕ) (x : Ω n) :
      ginibreCyclicCoordinateTransfer (p n) a (1-a) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x) :=
    (hInv n (z n x)).2.1
  let E₀ n : Set (Ω n) := {x | (∀ i, ginibreAngularStepEnergy (x i)<ε) ∧ ginibreOrderedFinProduct x=1}
  have hClosed (n : ℕ) (x : Ω n) (hx : x∈E₀ n) :
      ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1 :=
    hClosure (l n) 0 hZero (X n x) (fun i ↦ ((hInv n (z n x)).1 i).trans hrR)
      ζ x (fun i ↦ hHerm _) (fun i ↦ (hLog _ (hx.1 i)).2) (hTransfer n x) hx.2
  have hMem (n : ℕ) (x : Ω n) (i : Fin (l n+1)) :
      ‖ξ n x i‖≤A*ginibreGeometricMemory (p n) m (fun j ↦ ‖ζ (x j)‖) i :=
    (hInv n (z n x)).2.2.2.2.1 i
  refine ⟨ε,ζ,X,hε,hζ,hX,hHerm,hLog,hTransfer,⟨m,A,hm₀.le,hm,hA,hMem⟩,
    (fun n x hx hp ↦ hClosed n x ⟨hx,hp⟩),?_⟩
  let ρ n := crossoverCompactMovingLogRadius (t n)
  obtain ⟨J,hJ,hMom₄₀⟩ := hMom 40 (by decide)
  let E n : Set (Ω n) := {x | ∃ i, ρ n<‖ζ (x i)‖}
  have hExit : Tendsto (fun n ↦ (ν n).real (E n)) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverCompactBridge_maxLog_of_moments k hT l t ht ht₀ hTime hl ζ hJ.le hMom₄₀
  let C := A/(1-m)
  have hC : 0<C := div_pos hA (sub_pos.mpr hm)
  have hρ₀ (n : ℕ) : 0≤ρ n := (crossoverCompactMovingLogRadius_pos (ht n)).le
  have hBound (n : ℕ) (x : Ω n) (hx : x∉E n) (i : Fin (l n+1)) :
      ‖ξ n x i‖≤C*ρ n ∧ ‖ξ n x i-Y n x i‖≤C*(ρ n)^2 := by
    have hSmall (j : Fin (l n+1)) : ‖ζ (x j)‖≤ρ n := le_of_not_gt fun hj ↦ hx ⟨j,hj⟩
    obtain ⟨hξ,hDiff⟩ := (hInv n (z n x)).2.2.2.2
    refine ⟨(hξ i).trans ?_,(hDiff i).trans ?_⟩
    · refine (mul_le_mul_of_nonneg_left
        (ginibreGeometricMemory_le_const (p n) hm₀.le hm _ (fun _ ↦ norm_nonneg _) hSmall i) hA.le).trans_eq ?_
      unfold C
      ring
    · refine (mul_le_mul_of_nonneg_left (ginibreGeometricMemory_le_const (p n) hm₀.le hm _
        (fun _ ↦ sq_nonneg _) (fun j ↦ pow_le_pow_left₀ (norm_nonneg _) (hSmall j) 2) i) hA.le).trans_eq ?_
      unfold C
      ring
  let Rₙ n := C*ρ n
  have hRₙ : Tendsto Rₙ atTop (𝓝 0) := by
    simpa only [Rₙ,ρ,mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul C
  have hCube : Tendsto (fun n ↦ (l n+1:ℝ)*(ρ n)^3) atTop (𝓝 0) := by
    simpa only [ρ,Nat.cast_add,Nat.cast_one] using
      tendsto_crossoverCompactMovingLogRadius_cube_zero (fun n ↦ l n+1) t ht ht₀
        (by simpa only [Nat.cast_add,Nat.cast_one] using hTime)
  have hRCube : Tendsto (fun n ↦ (l n+1:ℝ)*(Rₙ n)^3) atTop (𝓝 0) := by
    simpa only [Rₙ,mul_pow,mul_zero,zero_mul,mul_assoc,mul_left_comm,mul_comm] using hCube.const_mul (C^3)
  have hClip : Tendsto (fun n ↦ (ν n).real {x | ∃ i, Rₙ n<ginibreMatrixOperatorNorm (ξ n x i)}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)) hExit
    rintro x ⟨i,hi⟩
    by_contra hx
    exact hi.not_ge (hBound n x hx i).1
  have hRem (u : ℝ) (hu : 0<u) : Tendsto (fun n ↦ (ν n).real
      {x | u<Rₙ n*∑ i, ginibreMatrixOperatorNorm (ξ n x i)^2}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hExit
    filter_upwards [hRCube.eventually_le_const hu] with n hn
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    by_contra hOut
    have hEnergy : (∑ i, ginibreMatrixOperatorNorm (ξ n x i)^2)≤(l n+1:ℝ)*(Rₙ n)^2 := by
      calc
        _ ≤ ∑ _ : Fin (l n+1), (Rₙ n)^2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hBound n x hOut i).1 2
        _ = _ := by simp [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact (show u<Rₙ n*∑ i, ginibreMatrixOperatorNorm (ξ n x i)^2 from hx).not_ge
      ((mul_le_mul_of_nonneg_left hEnergy (mul_nonneg hC.le (hρ₀ n))).trans
        ((show Rₙ n*((l n+1:ℝ)*(Rₙ n)^2)=(l n+1:ℝ)*(Rₙ n)^3 by ring).trans_le hn))
  let c : ℂ := ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)
  have hLinear (u : ℝ) (hu : 0<u) : Tendsto (fun n ↦ (ν n).real
      {x | u<‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖}) atTop (𝓝 0) := by
    have hd := hQ.div_const u
    simp only [zero_div] at hd
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hd
    filter_upwards [hI] with n hn
    let F (x : Ω n) := ‖crossoverCenterAngularHeatQuadratic ζ x-c‖
    have hF : Integrable F (ν n) := (hn.sub (integrable_const c)).norm
    have hSub : {x | u<‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖}⊆{x | u≤F x} :=
      fun x hx ↦ show u≤F x from
        (show u<‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖ from hx).le
    have hAux := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hF u
    apply (le_div_iff₀ hu).mpr
    have h := (mul_le_mul_of_nonneg_left (measureReal_mono hSub (measure_ne_top _ _)) hu.le).trans hAux
    rwa [mul_comm] at h
  have hQuadratic (e : ℝ) (he : 0<e) : Tendsto (fun n ↦ (ν n).real
      {x | e<‖crossoverCenterAngularQuadraticCoefficient (ξ n x)-c‖}) atTop (𝓝 0) := by
    obtain ⟨D,_,hStable⟩ := exists_norm_crossoverCenterAngularQuadraticCoefficient_sub_le k
    have hErr : Tendsto (fun n ↦ 3*D*C^2*((l n+1:ℝ)*(ρ n)^3)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hCube.const_mul (3*D*C^2)
    have h₁ := hExit.add (hLinear (e/2) (half_pos he))
    simp only [zero_add] at h₁
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h₁
    filter_upwards [hl.eventually_ge_atTop 2,hRₙ.eventually_le_const hC,hErr.eventually_le_const (half_pos he)] with n hn hnR hnE
    have hρ₁ : ρ n≤1 := by apply (le_of_mul_le_mul_left ?_ hC); simpa only [mul_one] using hnR
    let F : Set (Ω n) := {x | e/2<‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖}
    have hSub : {x | e<‖crossoverCenterAngularQuadraticCoefficient (ξ n x)-c‖}⊆E n∪F := by
      intro x hx
      by_contra hOut
      have ho : x∉E n := fun hh ↦ hOut (Or.inl hh)
      have hNormY (i : Fin (l n+1)) : ‖Y n x i‖≤2*C*ρ n := by
        calc
          _ = ‖ξ n x i-(ξ n x i-Y n x i)‖ := by rw [sub_sub_cancel]
          _ ≤ C*ρ n+C*(ρ n)^2 := (norm_sub_le _ _).trans (add_le_add (hBound n x ho i).1 (hBound n x ho i).2)
          _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hC.le (hρ₀ n)) (sub_nonneg.mpr hρ₁)]
      have hClose := hStable (l n) (by omega) (ξ n x) (Y n x)
        (fun i ↦ (hBound n x ho i).1) hNormY (fun i ↦ (hBound n x ho i).2)
      have hClose' : ‖crossoverCenterAngularQuadraticCoefficient (ξ n x)-crossoverCenterAngularQuadraticCoefficient (Y n x)‖≤e/2 :=
        hClose.trans ((by ring : D*(l n+1:ℝ)*(C*(ρ n)^2)*(C*ρ n+2*C*ρ n)=
          3*D*C^2*((l n+1:ℝ)*(ρ n)^3)).trans_le hnE)
      have hF : ‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖≤e/2 :=
        le_of_not_gt fun hh ↦ hOut (Or.inr hh)
      have hAll : ‖crossoverCenterAngularQuadraticCoefficient (ξ n x)-c‖≤e := by
        let Qξ := crossoverCenterAngularQuadraticCoefficient (ξ n x)
        let QY := crossoverCenterAngularQuadraticCoefficient (Y n x)
        change ‖Qξ-c‖≤e
        rw [show Qξ-c=(Qξ-QY)+(QY-c) by abel]
        exact (norm_add_le _ _).trans ((add_le_add hClose' hF).trans_eq (add_halves e))
      exact (show e<‖crossoverCenterAngularQuadraticCoefficient (ξ n x)-c‖ from hx).not_ge hAll
    exact (measureReal_mono hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hPhase := tendsto_measureReal_crossoverCenterAngularDeterminantPhaseRemoved ν k hk l ξ Rₙ hRₙ
    (.of_forall fun n ↦ mul_nonneg hC.le (hρ₀ n)) hClip hRem c hQuadratic
  refine ⟨hPhase,?_,?_,⟨Rₙ,(fun n ↦ mul_nonneg hC.le (hρ₀ n)),hRₙ,hRCube,hClip⟩,hQuadratic⟩
  · intro e he
    have hSigned := tendsto_measureReal_crossoverCenterAngularDeterminant_signed ν k l X E₀ hClosed _ hPhase e he
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)) hSigned
    rintro x ⟨hx,hp,hw,h⟩
    exact ⟨⟨hx,hp⟩,h⟩
  · obtain ⟨J₂,hJ₂,hMom₂⟩ := hMom 2 (by decide)
    obtain ⟨B,hB,hEnergy⟩ := exists_eventually_integral_crossoverCompactBridge_logPower_le
      k hT l t ht ht₀ hTime hl ζ (show 0<(2:ℕ) by decide) hJ₂.le hMom₂
    refine ⟨B*(T+1),mul_nonneg hB (by linarith),?_⟩
    filter_upwards [hEnergy,hTime.eventually_le_const (show T<T+1 by linarith)] with n hn hTot
    refine ⟨hn.1,hn.2.trans ?_⟩
    rw [Real.sq_sqrt (ht n).le,mul_assoc]
    exact mul_le_mul_of_nonneg_left hTot hB

theorem exists_tendsto_measureReal_crossoverCenterAngularNonlinearDeterminant_withMemory
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    let Ω n := Fin (l n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∃ (ε : ℝ) (ζ : G[k]→M[k]) (X : ∀ n, Ω n→V[k,l n]),
      0<ε ∧ Measurable ζ ∧ (∀ n, Measurable (X n)) ∧
      (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n x, let p := (finRotate (l n+1)).symm
              let a := ginibreAngularIncrementWeight 0
              ginibreCyclicCoordinateTransfer p a (1-a) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      (∃ m A : ℝ, 0≤m ∧ m<1 ∧ 0<A ∧ ∀ n (x : Ω n) i,
        ‖ginibreCyclicCoordinateMatrix (X n x) i‖≤
          A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (x j)‖) i) ∧
      (∀ n (x : Ω n), (∀ i, ginibreAngularStepEnergy (x i)<ε) → ginibreOrderedFinProduct x=1 →
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1) ∧
      (∀ e>0, Tendsto (fun n ↦ (ν n).real {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved
        (ginibreCyclicCoordinateMatrix (X n x))-Complex.exp ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖}) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ (ν n).real {x |
        (∀ i, ginibreAngularStepEnergy (x i)<ε) ∧ ginibreOrderedFinProduct x=1 ∧
        ∃ hw : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1,
          e<‖crossoverCenterAngularDeterminant (ginibreCyclicCoordinateMatrix (X n x))-
            (-1:ℂ)^((k:ℤ)*crossoverSourceCircleLoopWinding
              (crossoverSourceCompactDecodedTraceLoop (X n x) hw))*Complex.exp ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖}) atTop (𝓝 0)) := by
  obtain ⟨ε,ζ,X,hε,hζ,hX,hHerm,hLog,hTransfer,hMem,hClosed,hPhase,hSigned,_,_,_⟩ :=
    exists_tendsto_measureReal_crossoverCenterAngularNonlinearDeterminant_withMemoryAndMoments k hk hT l t ht ht₀ hTime hl
  exact ⟨ε,ζ,X,hε,hζ,hX,hHerm,hLog,hTransfer,hMem,hClosed,hPhase,hSigned⟩

theorem exists_tendsto_measureReal_crossoverCenterAngularNonlinearDeterminant
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    let Ω n := Fin (l n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∃ (ε : ℝ) (ζ : G[k]→M[k]) (X : ∀ n, Ω n→V[k,l n]),
      0<ε ∧ Measurable ζ ∧ (∀ n, Measurable (X n)) ∧
      (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n x, let p := (finRotate (l n+1)).symm
              let a := ginibreAngularIncrementWeight 0
              ginibreCyclicCoordinateTransfer p a (1-a) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      (∀ n (x : Ω n), (∀ i, ginibreAngularStepEnergy (x i)<ε) → ginibreOrderedFinProduct x=1 →
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1) ∧
      (∀ e>0, Tendsto (fun n ↦ (ν n).real {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved
        (ginibreCyclicCoordinateMatrix (X n x))-Complex.exp ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖}) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ (ν n).real {x |
        (∀ i, ginibreAngularStepEnergy (x i)<ε) ∧ ginibreOrderedFinProduct x=1 ∧
        ∃ hw : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1,
          e<‖crossoverCenterAngularDeterminant (ginibreCyclicCoordinateMatrix (X n x))-
            (-1:ℂ)^((k:ℤ)*crossoverSourceCircleLoopWinding
              (crossoverSourceCompactDecodedTraceLoop (X n x) hw))*Complex.exp ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖}) atTop (𝓝 0)) := by
  obtain ⟨ε,ζ,X,hε,hζ,hX,hHerm,hLog,hTransfer,_,hClosed,hPhase,hSigned⟩ :=
    exists_tendsto_measureReal_crossoverCenterAngularNonlinearDeterminant_withMemory k hk hT l t ht ht₀ hTime hl
  exact ⟨ε,ζ,X,hε,hζ,hX,hHerm,hLog,hTransfer,hClosed,hPhase,hSigned⟩

end NHBandPoisson
