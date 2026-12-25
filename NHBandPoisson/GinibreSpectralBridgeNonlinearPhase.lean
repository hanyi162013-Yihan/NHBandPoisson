module

public import NHBandPoisson.GinibreSpectralBridgeScaledPhase
public import NHBandPoisson.GinibreSpectralBridgeMoments
public import NHBandPoisson.GinibreCyclicChartInverseMap
public import NHBandPoisson.GinibreAngularActionMeasurable

/-! The nonlinear inverse angular chart has the same short-time squared
phase bound as the linear chart, with a quadratically small error. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

private theorem memLp_and_integral_sq_le_of_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {θ φ : Ω → ℝ} (hφ : MemLp φ 2 μ)
    (hR : MemLp (fun x ↦ θ x-φ x) 2 μ) :
    MemLp θ 2 μ ∧ (∫ x, (θ x)^2 ∂μ)≤
      2*((∫ x, (φ x)^2 ∂μ)+(∫ x, (θ x-φ x)^2 ∂μ)) := by
  have he : (fun x ↦ φ x+(θ x-φ x))=θ := by funext x; ring
  have hθ : MemLp θ 2 μ := he ▸ hφ.add hR
  have hp := (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).mp hφ
  have hr := (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mp hR
  refine ⟨hθ,?_⟩
  rw [← integral_add hp hr,← integral_const_mul]
  apply integral_mono ((memLp_two_iff_integrable_sq hθ.aestronglyMeasurable).mp hθ)
    ((hp.add hr).const_mul _)
  intro x
  change (θ x)^2≤2*((φ x)^2+(θ x-φ x)^2)
  nlinarith [sq_nonneg (2*φ x-θ x)]

set_option maxHeartbeats 5000000 in
theorem exists_ginibreSpectralHeatBridge_nonlinear_phase_le (k : ℕ) (hk : 0<k)
    {qMax R sMax A : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1)
    (hR : 0<R) (hsMax : 0<sMax) (hA : 0<A) :
    ∃ B b D : ℝ, 0<B ∧ 0<b ∧ b<1 ∧ 0<D ∧ ∀ δ : ℝ, 0<δ →
    ∃ (T ε P : ℝ) (ζ : G[k] → M[k]),
      0<T ∧ 0<ε ∧ ε≤δ ∧ 0<P ∧ Measurable ζ ∧
      (∀ u, (ζ u).IsHermitian) ∧ (∀ u, ‖ζ u‖≤sMax) ∧
      (∀ u, ginibreAngularStepEnergy u<ε →
        ζ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧
      ∀ l : ℕ, 1≤l → ∀ q ∈ Icc (0:ℝ) qMax,
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ∃ ξ : (Fin (l+1) → G[k]) → (Fin (l+1) → M[k]), Measurable ξ ∧
        (∀ x i, (ξ x i).IsHermitian ∧ ‖ξ x i‖≤R) ∧
        (∀ x, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=ζ ∘ x) ∧
        (∀ x i, ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) ∧
        (∀ W : ℝ, 0≤W → ∀ x,
          |(ginibreCyclicOrdinaryAngularAction p W q (ξ x)).re+
            (W*(1-q)/3)*(∑ i, ginibreHilbertSchmidtSq (ζ (x i)))|≤
            B*(W*(∑ i, ‖ζ (x i)‖^4)+∑ i, ‖ζ (x i)‖^2)) ∧
        ∀ τ W : ℝ, 0<τ → 0<W → τ≤A/W → (l+1:ℝ)*τ≤T →
          let ν := ginibreSpectralHeatBridge k τ l
          let θ (x : Fin (l+1) → G[k]) := (ginibreCyclicOrdinaryAngularAction p W q (ξ x)).im
          MemLp θ 2 ν ∧ (∫ x, (θ x)^2 ∂ν)≤P*(l+1:ℝ)/W := by
  obtain ⟨δ₀,hδ₀,hAction⟩ := exists_norm_ginibreCyclicOrdinaryAngularAction_error_le k hk hq₀ hq₁
  obtain ⟨r,s,b,D,_,hr,hs,hb,hb₁,hD,hInverse⟩ :=
    exists_ginibreCyclicChartInverseMap k hk hq₀ hq₁ (lt_min hR hδ₀)
  obtain ⟨C,hC,hAction⟩ := hAction b D hb.le hb₁ hD
  refine ⟨C,b,D,hC,hb,hb₁,hD,fun δ hδ ↦ ?_⟩
  let s₀ := min s (min sMax 1)
  have hs₀ : 0<s₀ := lt_min hs (lt_min hsMax zero_lt_one)
  obtain ⟨T₁,ε,B₁,ζ,hT₁,hε,hεδ,hB₁,hζ,hHerm,hExp,hZero,hCut,hMoment,hPhase⟩ :=
    exists_ginibreSpectralHeatBridge_linear_phase_le k hk hq₀ hq₁ hδ hs₀ hA
  obtain ⟨T₂,J,hT₂,hJ,hMarginal⟩ := exists_ginibreSpectralHeatBridge_memLp_marginal k (E:=M[k])
  obtain ⟨v,hv,h4⟩ := hMoment 4 (by decide)
  obtain ⟨w,hw,h8⟩ := hMoment 8 (by decide)
  let T := min (min T₁ T₂) 1
  have hT : 0<T := lt_min (lt_min hT₁ hT₂) zero_lt_one
  let K := C*(A*(J*w)^4+(J*v)^2)
  have hK : 0<K := by unfold K; positivity
  let P := 2*(B₁+K^2*A)
  refine ⟨T,ε,P,ζ,hT,hε,hεδ,by unfold P; positivity,hζ,hHerm,
    fun u ↦ (hCut u).trans ((min_le_right _ _).trans (min_le_left _ _)),hExp,hZero,?_⟩
  intro l hl q hq p β₀ β₁
  let Ω := Fin (l+1) → G[k]
  let z (x : Ω) : Fin (l+1) → M[k] := ζ ∘ x
  have hz : Measurable z := measurable_pi_iff.mpr (fun i ↦ hζ.comp (measurable_pi_apply i))
  let : BorelSpace (Fin (l+1) → M[k]) :=
    inferInstanceAs (BorelSpace (Fin (l+1) → Fin k → Fin k → ℂ))
  let Z : Set (Fin (l+1) → M[k]) := {a | ∀ i, (a i).IsHermitian ∧ ‖a i‖≤s}
  let z' (x : Ω) : Z := ⟨z x,fun i ↦ ⟨hHerm (x i),(hCut (x i)).trans (min_le_left _ _)⟩⟩
  have hz' : Measurable z' := hz.subtype_mk
  obtain ⟨X,hX,hXdata⟩ := hInverse l q hq
  let ξ (x : Ω) : Fin (l+1) → M[k] := ginibreCyclicCoordinateMatrix (X (z' x))
  have hξ : Measurable ξ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine Measurable.of_eval_matrix _ fun a c ↦ ?_
    have hEval : Continuous (fun A : M[k] ↦ A a c) :=
      (continuous_apply c).comp (show Continuous (fun A : M[k] ↦ A a) from continuous_apply a)
    have he : Continuous (fun y : Z ↦ ginibreCyclicCoordinateMatrix (X y) i a c) :=
      hEval.comp
        ((ginibreHermitianCoordinateMap k).continuous.comp
          ((ginibreAngularCoordinateSlice k i).continuous.comp hX))
    exact he.measurable.comp hz'
  have hξR (x : Ω) (i : Fin (l+1)) : (ξ x i).IsHermitian ∧ ‖ξ x i‖≤r :=
    ⟨(hXdata (z' x)).2.2.1 i,(hXdata (z' x)).1 i⟩
  have hTrans (x : Ω) : ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=z x :=
    (hXdata (z' x)).2.2.2.1
  have hMem (x : Ω) (i : Fin (l+1)) :
      ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖z x j‖) i :=
    (hXdata (z' x)).2.2.2.2.1 i
  let Y (x : Ω) := ginibreCyclicLinearFilterInverse p β₀ β₁ (l+1) (z x)
  let Q (W : ℝ) (x : Ω) := -(W*(1-q)/3)*(∑ i, ginibreHilbertSchmidtSq (z x i))
  let Φ (W : ℝ) (x : Ω) := W*(∑ i, (ginibreAngularLogCubic q (Y x (p i)) (Y x i)).im)
  let F (W : ℝ) (x : Ω) := ginibreCyclicOrdinaryAngularAction p W q (ξ x)
  let E (W : ℝ) (x : Ω) := W*(∑ i, ‖z x i‖^4)+∑ i, ‖z x i‖^2
  have hPoint (W : ℝ) (hW : 0≤W) (x : Ω) :
      ‖F W x-((Q W x:ℂ)+Complex.I*(Φ W x:ℂ))‖≤C*E W x :=
    hAction p q W hq hW (ξ x) (z x) (Y x)
      (fun i ↦ ⟨(hξR x i).1,(hξR x i).2.trans (hr.trans (min_le_right _ _))⟩)
      (fun i ↦ (hCut (x i)).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hMem x) (hXdata (z' x)).2.2.2.2.2 (hTrans x)
  refine ⟨ξ,hξ,fun x i ↦ ⟨(hξR x i).1,(hξR x i).2.trans (hr.trans (min_le_left _ _))⟩,
    hTrans,hMem,?_,?_⟩
  · intro W hW x
    have he := Complex.abs_re_le_norm (F W x-((Q W x:ℂ)+Complex.I*(Φ W x:ℂ)))
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,
      Complex.ofReal_im,neg_zero,add_zero] at he
    have ht := he.trans (hPoint W hW x)
    simpa only [Q,F,E,z,Function.comp_apply,neg_mul,sub_neg_eq_add] using ht
  · intro τ W hτ hW hτW hSmall ν θ
    have hShort : (l+1:ℝ)*τ≤1 := hSmall.trans (min_le_right _ _)
    have hτ₁ : τ≤1 := by
      have hL : 1≤(l+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg l)
      exact ((one_mul τ).symm.le.trans (mul_le_mul_of_nonneg_right hL hτ.le)).trans hShort
    have hTime₁ : (l+1:ℝ)*τ≤T₁ :=
      hSmall.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hTime₂ : (l+1:ℝ)*τ≤T₂ :=
      hSmall.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hLinear : MemLp (Φ W) 2 ν ∧ (∫ x, (Φ W x)^2 ∂ν)≤B₁*(l+1:ℝ)/W := by
      have h := hPhase τ W hτ hW hτW (l+1) (by omega)
        (by simpa only [Nat.cast_add,Nat.cast_one] using hTime₁) q hq (by omega)
      simpa [Nat.add_sub_cancel,ν,Φ,Y,z,p,β₀,β₁,Function.comp_def] using h
    have hθ : Measurable θ := Complex.continuous_im.measurable.comp
      ((measurable_ginibreCyclicOrdinaryAngularAction p W q).comp hξ)
    let err (x : Ω) := θ x-Φ W x
    have herr : AEStronglyMeasurable err ν := hθ.aestronglyMeasurable.sub hLinear.1.aestronglyMeasurable
    have hIm (x : Ω) : |err x|≤C*E W x := by
      have he := Complex.abs_im_le_norm (F W x-((Q W x:ℂ)+Complex.I*(Φ W x:ℂ)))
      simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.I_mul_im,
        Complex.ofReal_re,zero_add] at he
      exact he.trans (hPoint W hW.le x)
    have hZ₄ := hMarginal τ hτ l hl hTime₂ 4 (by decide) ζ (v*Real.sqrt τ)
      (by positivity) (h4 τ hτ hτ₁).1 (h4 τ hτ hτ₁).2
    have hZ₈ := hMarginal τ hτ l hl hTime₂ 8 (by decide) ζ (w*Real.sqrt τ)
      (by positivity) (h8 τ hτ hτ₁).1 (h8 τ hτ hτ₁).2
    have hErr := memLp_and_eLpNorm_ginibreAngularRemainder_le
      (fun i (x : Ω) ↦ z x i) (μ:=ν)
      (fun i ↦ by simpa only [z,Function.comp_apply,ν,Nat.cast_ofNat] using (hZ₄ i).1)
      (fun i ↦ by simpa only [z,Function.comp_apply,ν,Nat.cast_ofNat] using (hZ₈ i).1)
      (show 0≤J*(v*Real.sqrt τ) by positivity) (show 0≤J*(w*Real.sqrt τ) by positivity)
      hW.le hC.le (fun i ↦ by simpa only [z,Function.comp_apply,ν,Nat.cast_ofNat] using (hZ₄ i).2)
      (fun i ↦ by simpa only [z,Function.comp_apply,ν,Nat.cast_ofNat] using (hZ₈ i).2) herr (ae_of_all _ hIm)
    have hScale : W*τ≤A := (le_div_iff₀ hW).mp hτW |>.trans_eq' (mul_comm τ W)
    have hE : eLpNorm err 2 ν≤ENNReal.ofReal (K*((l+1:ℝ)*τ)) := by
      refine hErr.2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,
        show J*(w*Real.sqrt τ)=(J*w)*Real.sqrt τ by ring,
        show J*(v*Real.sqrt τ)=(J*v)*Real.sqrt τ by ring]
      have hsqrt : (Real.sqrt τ)^4=τ^2 := by
        rw [show (Real.sqrt τ)^4=((Real.sqrt τ)^2)^2 by ring,Real.sq_sqrt hτ.le]
      simp only [mul_pow,hsqrt,Real.sq_sqrt hτ.le]
      have ht := mul_le_mul_of_nonneg_right hScale
        (show 0≤(J*w)^4*τ by positivity)
      calc
        _ = C*(l+1:ℝ)*((W*τ)*((J*w)^4*τ)+(J*v)^2*τ) := by ring
        _ ≤ C*(l+1:ℝ)*(A*((J*w)^4*τ)+(J*v)^2*τ) := by gcongr
        _ = _ := by unfold K; ring
    have hSq := (ginibreMemLp_two_and_integral_sq_le herr (by positivity) hE).2
    have hTot := memLp_and_integral_sq_le_of_sub hLinear.1 hErr.1
    refine ⟨hTot.1,hTot.2.trans ?_⟩
    have hτ' : (l+1:ℝ)*τ≤A*((l+1:ℝ)/W) := by
      exact (mul_le_mul_of_nonneg_left hτW (by positivity)).trans_eq (by ring)
    have hτ'' : ((l+1:ℝ)*τ)^2≤A*((l+1:ℝ)/W) := by
      rw [sq]
      exact (mul_le_of_le_one_left (by positivity) hShort).trans hτ'
    have hSq' : (K*((l+1:ℝ)*τ))^2≤K^2*(A*((l+1:ℝ)/W)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hτ'' (sq_nonneg K)
    calc
      _ ≤ 2*(B₁*(l+1:ℝ)/W+K^2*(A*((l+1:ℝ)/W))) :=
        mul_le_mul_of_nonneg_left (add_le_add hLinear.2 (hSq.trans hSq')) (by norm_num)
      _ = _ := by unfold P; ring

end NHBandPoisson
