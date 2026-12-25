module

public import NHBandPoisson.CrossoverCompactActionTaylor
public import NHBandPoisson.CrossoverCompactLinearCorrectionReplacement
public import NHBandPoisson.CrossoverCompactQuarticReality
public import NHBandPoisson.GinibreHermitianFrobeniusPairing

/-! Resolve the compact action into its heat quadratic, stationary
real corrections, linear-filter phase, and quartic inverse variation. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ} {J : Type*}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem isHermitian_ginibreCyclicLinearFilterInverse (p : J→J) (a b : ℝ) (L : ℕ)
    (z : J→M) (hz : ∀ j,(z j).IsHermitian) (i : J) :
    (ginibreCyclicLinearFilterInverse p a b L z i).IsHermitian := by
  change (ginibreCyclicLinearFilterInverse p a b L z i)ᴴ=_
  simp only [ginibreCyclicLinearFilterInverse,ginibreCyclicGeometricSum,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum,star_trivial,(hz _).eq]

theorem ginibreAngularMixedCubic_eq_real {X Y : M} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((ginibreAngularMixedCubic X Y).re:ℂ)=ginibreAngularMixedCubic X Y := by
  simp only [ginibreAngularMixedCubic,Matrix.trace_sub,Complex.sub_re,Complex.ofReal_sub]
  rw [ginibreHermitian_trace_mul_eq_ofReal_re hX (hY.pow 2),
    ginibreHermitian_trace_mul_eq_ofReal_re (hX.pow 2) hY]

variable [Fintype J]

def crossoverCompactLinearActionRealCorrection (p : J≃J) (W q : ℝ) (Y : J→M) : ℝ :=
  W*(∑ i,(crossoverCompactAngularLogQuartic q (Y (p i)) (Y i)).re)-
    (W*(1-q)/36)*(∑ i,crossoverCompactFilterCommutatorSq q (Y (p i)) (Y i))-
    (k:ℝ)*crossoverCompactLogDetQuadratic p Y

def crossoverCompactLinearActionPhase (p : J≃J) (W : ℝ) (Y : J→M) : ℝ :=
  (W/54)*(∑ i,(ginibreAngularMixedCubic (Y (p i)) (Y i)).re)

def crossoverCompactInverseVariationAction (p : J≃J) (W : ℝ) (Y Q : J→M) : ℂ :=
  (W:ℂ)*(Complex.I/54)*(∑ i,crossoverAngularMixedCubicVariation
    (Y (p i)) (Y i) (-(Q (p i))) (-(Q i)))

set_option maxHeartbeats 8500000 in
theorem exists_norm_crossoverCompactChartAction_sub_linearCorrections_le
    (hk : 0<k) {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ (l : ℕ) {q W : ℝ},q∈Icc (0:ℝ) qMax → 0≤W →
      ∀ (ξ ζ : Fin (l+1)→M) {r : ℝ},(∀ i,(ξ i).IsHermitian ∧ ‖ξ i‖≤r) → r≤δ →
      (∀ i,(ζ i).IsHermitian) →
      let p := (finRotate (l+1)).symm
      let a := ginibreAngularIncrementWeight q
      let b := 1-a
      ginibreCyclicIncrementTransfer p a b ξ=ζ →
      let Ψ := ginibreCyclicLinearFilterInverse p a b (l+1)
      let Y := Ψ ζ
      let Q := Ψ (crossoverCompactFilteredCommutator p a b Y)
      let H := -(W*(1-q)/3)*(∑ i,ginibreHilbertSchmidtSq (ζ i))
      let R := crossoverCompactLinearActionRealCorrection p W q Y
      let θ := crossoverCompactLinearActionPhase p W Y
      let V := crossoverCompactInverseVariationAction p W Y Q
      ‖ginibreCyclicOrdinaryAngularAction p W q ξ-((H:ℂ)+(R:ℂ)+Complex.I*(θ:ℂ)+V)‖
        ≤C*(l+1:ℝ)*(W*r^5+r^3) := by
  obtain ⟨A,δ,hA,hδ,hTaylor⟩ := exists_norm_crossoverCompactAction_sub_heatTaylor_le
    (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨B,ε,hB,hε,hReplace⟩ := exists_crossoverCompactCorrection_linear_replacement_le
    (k:=k) hk hqMax₀ hqMax₁
  refine ⟨A+(2+(k:ℝ))*B,min δ ε,by positivity,lt_min hδ hε,?_⟩
  intro l q W hq hW ξ ζ r hξ hr hζ p a b hTransfer Ψ Y Q H R θ V
  have hr₀ : 0≤r := (norm_nonneg (ξ 0)).trans (hξ 0).2
  have hY (i : Fin (l+1)) : (Y i).IsHermitian :=
    isHermitian_ginibreCyclicLinearFilterInverse p a b (l+1) ζ hζ i
  let K (z : Fin (l+1)→M) := ∑ i,crossoverCompactFilterCommutatorSq q (z (p i)) (z i)
  let P (z : Fin (l+1)→M) := ∑ i,crossoverCompactAngularLogQuartic q (z (p i)) (z i)
  let D (z : Fin (l+1)→M) := crossoverCompactLogDetQuadratic p z
  let F (z : Fin (l+1)→M) := (H:ℂ)+(W:ℂ)*(P z)-
    ((W*(1-q)/36*K z:ℝ):ℂ)-((k:ℝ)*D z:ℝ)+Complex.I*(θ:ℂ)+V
  have hP : ((P Y).re:ℂ)=P Y := by
    simp only [P,Complex.re_sum,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (crossoverCompactAngularLogQuartic_eq_real q _ _ (hY (p i)) (hY i)).symm
  have hPhase :
      (W:ℂ)*(Complex.I/54)*(∑ i,ginibreAngularMixedCubic (Y (p i)) (Y i))=Complex.I*(θ:ℂ) := by
    dsimp only [θ,crossoverCompactLinearActionPhase]
    push_cast
    simp only [ginibreAngularMixedCubic_eq_real (hY _) (hY _)]
    ring
  have hMain :
      ‖ginibreCyclicOrdinaryAngularAction p W q ξ-F ξ‖≤A*(l+1:ℝ)*(W*r^5+r^3) := by
    have h := hTaylor l hq hW ξ hξ (hr.trans (min_le_left _ _))
    dsimp only at h
    rw [hTransfer] at h
    let U : ℂ := (W:ℂ)*((((-((1-q)/3)*(∑ i,ginibreHilbertSchmidtSq (ζ i))):ℝ):ℂ)+
      (((-((1-q)/3)*K ξ/12):ℝ):ℂ)+P ξ+
      Complex.I/54*(∑ i,(ginibreAngularMixedCubic (Y (p i)) (Y i)+
        crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i)))))-
      (k:ℂ)*(D ξ:ℂ)
    have hU : ‖ginibreCyclicOrdinaryAngularAction p W q ξ-U‖≤A*(l+1:ℝ)*(W*r^5+r^3) := h
    have hF : U=F ξ := by
      dsimp only [U,F,H,V,crossoverCompactInverseVariationAction]
      simp only [Finset.sum_add_distrib,mul_add]
      rw [← hPhase]
      push_cast
      ring
    rwa [hF] at hU
  obtain ⟨hPerr,hKerr,hDerr⟩ := hReplace l q hq ξ r (fun i ↦ (hξ i).2) (hr.trans (min_le_right _ _))
  rw [hTransfer] at hPerr hKerr hDerr
  have hCoeff : 0≤W*(1-q)/36 := by
    have : 0≤1-q := sub_nonneg.mpr (hq.2.trans hqMax₁.le)
    positivity
  have hCoeff' : W*(1-q)/36≤W := by
    calc
      _ = W*((1-q)/36) := by ring
      _ ≤ W := mul_le_of_le_one_right hW (by linarith [hq.1])
  have hDiff :
      F ξ-F Y=(W:ℂ)*(P ξ-P Y)-
        ((W*(1-q)/36*(K ξ-K Y):ℝ):ℂ)-(((k:ℝ)*(D ξ-D Y):ℝ):ℂ) := by
    dsimp only [F]
    push_cast
    ring
  have hSmall : ‖F ξ-F Y‖≤(2+(k:ℝ))*B*(l+1:ℝ)*(W*r^5+r^3) := by
    rw [hDiff]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW,
      abs_of_nonneg hCoeff,abs_of_nonneg (show (0:ℝ)≤(k:ℝ) from Nat.cast_nonneg k)]
    calc
      _ ≤ W*(B*(l+1:ℝ)*r^5)+W*(B*(l+1:ℝ)*r^5)+(k:ℝ)*(B*(l+1:ℝ)*r^3) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hPerr hW)
          (mul_le_mul hCoeff' hKerr (abs_nonneg _) hW))
          (mul_le_mul_of_nonneg_left hDerr (Nat.cast_nonneg _))
      _ ≤ (2+(k:ℝ))*B*(l+1:ℝ)*(W*r^5+r^3) := by
        have h₁ : 0≤(k:ℝ)*B*(l+1:ℝ)*(W*r^5) := by positivity
        have h₂ : 0≤2*B*(l+1:ℝ)*r^3 := by positivity
        nlinarith only [h₁,h₂]
  have hR : (R:ℂ)=(W:ℂ)*(P Y)-((W*(1-q)/36*K Y:ℝ):ℂ)-((k:ℝ)*D Y:ℝ) := by
    dsimp only [R,crossoverCompactLinearActionRealCorrection]
    rw [← Complex.re_sum]
    change ((W*(P Y).re-(W*(1-q)/36)*K Y-(k:ℝ)*D Y:ℝ):ℂ)=_
    rw [Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_mul,hP]
  have hFY : F Y=(H:ℂ)+(R:ℂ)+Complex.I*(θ:ℂ)+V := by
    rw [hR]
    dsimp only [F]
    ring
  rw [← hFY,show ginibreCyclicOrdinaryAngularAction p W q ξ-F Y=
    (ginibreCyclicOrdinaryAngularAction p W q ξ-F ξ)+(F ξ-F Y) by abel]
  exact (norm_add_le _ _).trans ((add_le_add hMain hSmall).trans_eq (by ring))

end NHBandPoisson
