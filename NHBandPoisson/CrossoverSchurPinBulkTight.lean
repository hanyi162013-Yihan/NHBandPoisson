module

public import NHBandPoisson.CrossoverSchurPinBulkMeasure
public import NHBandPoisson.CrossoverSchurPinBulkRegular
public import NHBandPoisson.CrossoverSchurPinTrueMassLimit

/-! Global tightness of the unnormalized, annealed Schur pin at a moving
interior bulk center. The true positive frame is tilted by its squared
bulk modulus. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set Metric
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U" => ComplexUnitary (Fin 2)
local notation "X[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

def crossoverSchurPinBulkEnvelope {l : ℕ} (A : ℝ) (W : ℕ) (x : X[l]) : ℝ :=
  Real.exp (A*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)+
    crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ)))

theorem measurable_crossoverSchurPinBulkEnvelope {l : ℕ} (A : ℝ) (W : ℕ) :
    Measurable (crossoverSchurPinBulkEnvelope (l:=l) A W) :=
  (((measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField).const_mul (A*(W:ℝ))).add
    (measurable_crossoverPositivePhysicalFrameAction.div_const _)).exp

theorem exists_trueFrame_crossoverSchurPinBulkEnvelope_sq (q : ℕ → ℝ) {q₀ δ τ A : ℝ} (hA : 0≤A)
    (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1) (hq : ∀ n, 0≤q n) (hBulk : ∀ n, q n≤1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    ∃ η C : ℝ, 0<η ∧ 0≤C ∧
      (∀ n (x : X[l n]), x∈ginibreFrameClippingBox η → ∀ i,
        ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) ∧
      ∀ᶠ n in atTop, (∫⁻ x in ginibreFrameClippingBox η, ENNReal.ofReal (crossoverSchurPinBulkEnvelope A (W n) x)^2
        ∂ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)) ≤ ENNReal.ofReal C := by
  obtain ⟨r,hr,B,hB,hQ⟩ := exists_eventually_trueFrame_clipped_quartic_moment 1 q hq₀ hδ hδ' hq hBulk
    hQL l W hL hW hWide hτ hRatio (show 0≤4*A by positivity)
  obtain ⟨D,hD,hG⟩ := exists_eventually_lintegral_exp_crossoverPositivePhysicalFrameAction_le 1 q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio
  let p := Real.sqrt (Fintype.card (GinibreHermitianComponent 2):ℝ)+1
  have hp : 0<p := by dsimp [p]; positivity
  let η := min r (1/(160*p))
  have hη : 0<η := lt_min hr (by positivity)
  refine ⟨η,(B+D).toReal,hη,ENNReal.toReal_nonneg,?_,?_⟩
  · intro n x hx i
    have hs : Real.sqrt (Fintype.card (GinibreHermitianComponent 2):ℝ)≤p := le_add_of_nonneg_right zero_le_one
    exact (ginibreFrameCoordinateSize_le_clipping hη.le x hx i).trans
      ((mul_le_mul hs (min_le_right _ _) hη.le hp.le).trans_eq (by field_simp [hp.ne']))
  have hlong : Tendsto (fun n ↦ 2*(l n+1:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hL))).const_mul (2:ℝ)
  filter_upwards [hQ η hη (min_le_left _ _),hG,hlong.eventually_le_const hδ] with n hn hg hL'
  rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hB,hD⟩)]
  let Q (x : X[l n]) := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let G (x : X[l n]) := crossoverPositivePhysicalFrameAction x
  have he x : ENNReal.ofReal (crossoverSchurPinBulkEnvelope A (W n) x)^2 ≤
      ENNReal.ofReal (Real.exp ((4*A)*(W n:ℝ)*Q x))+ENNReal.ofReal (Real.exp (δ*G x)) := by
    rw [crossoverSchurPinBulkEnvelope,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    have h₁ : 4*(G x/(2*(l n+1:ℝ))) ≤ δ*G x := by
      have h := mul_le_mul_of_nonneg_right hL' (crossoverPositivePhysicalFrameAction_nonneg x)
      rw [show 4*(G x/(2*(l n+1:ℝ))) = (2*(l n+1:ℝ)⁻¹)*G x by rw [div_eq_mul_inv,_root_.mul_inv_rev]; ring]
      exact h
    change ENNReal.ofReal (Real.exp ((2:ℝ)*(A*(W n:ℝ)*Q x+G x/(2*(l n+1:ℝ))))) ≤ _
    by_cases h : G x/(2*(l n+1:ℝ)) ≤ A*(W n:ℝ)*Q x
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h]))).trans (le_add_of_nonneg_right zero_le)
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [le_of_not_ge h,h₁]))).trans (le_add_of_nonneg_left zero_le)
  refine (lintegral_mono he).trans ?_
  have hqm : Measurable Q := measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField
  rw [lintegral_add_left ((hqm.const_mul ((4*A)*(W n:ℝ))).exp.ennreal_ofReal)]
  exact add_le_add hn ((lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl)).trans hg)

theorem crossoverSchurPinBulkOrbital_regular_bound {l W : ℕ} (hW : 0<W) {A : ℝ} (hA : 0≤A)
    (a z : ℂ) (D : Set ℂ) (x : X[l]) {B r : ℝ} (hB : 0<B) (hr : 0<r)
    (hG : (∫⁻ v : ℂ in D, ENNReal.ofReal (Real.exp (-(((B^2)⁻¹/2)*‖v‖^2)))) ≤ ENNReal.ofReal r)
    (hE : ∀ T : M, T.trace=0 → crossoverSourcePositiveShiftedExponent W a T x ≤
      -(crossoverSourcePositiveFiniteCost W T x)/2+A*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)) :
    let J := ENNReal.ofReal (crossoverSchurPinBulkEnvelope A W x)
    let bad := {y : X[l] | ∃ i, B<‖ginibreFramePhysicalPrefix y i‖}
    crossoverSchurPinBulkOrbital l W a z D x ≤ ENNReal.ofReal r*J^2+
      ENNReal.ofReal (2*Real.pi)*(bad.indicator (fun _ ↦ ENNReal.ofReal r⁻¹) x+ENNReal.ofReal r*J^2) := by
  intro J bad
  let Q := A*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let G := crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ))
  let T (u : U) (v : ℂ) := crossoverSchurPinRotatedSource u z (-z) v
  have hq : 0≤Q := mul_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) (ginibreFrameFieldQuartic_nonneg _)
  have hg : 0≤G := div_nonneg (crossoverPositivePhysicalFrameAction_nonneg x) (by positivity)
  have hJ : ENNReal.ofReal (Real.exp Q)≤J^2 := by
    change _ ≤ ENNReal.ofReal (Real.exp (Q+G))^2
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by norm_num; linarith))
  have hT (u : U) (v : ℂ) : (T u v).trace=0 := by
    change (u.valᴴ*!![z,v;0,-z]*u.val).trace=0
    rw [Matrix.trace_mul_cycle,complexUnitary_mul_conjTranspose,Matrix.one_mul]
    simp [Matrix.trace,Fin.sum_univ_two]
  let F (u : U) (v : ℂ) := ENNReal.ofReal (Real.exp (-((1/2:ℝ)*crossoverSourcePositiveFiniteCost W (T u v) x)))
  have h₁ : crossoverSchurPinBulkOrbital l W a z D x ≤ ENNReal.ofReal (Real.exp Q)*
      (∫⁻ u : U, ∫⁻ v in D, F u v ∂volume ∂complexUnitaryHaar (Fin 2)) := by
    calc
      _ ≤ ∫⁻ u : U, ∫⁻ v in D, ENNReal.ofReal (Real.exp Q)*F u v ∂volume ∂complexUnitaryHaar (Fin 2) := by
        apply lintegral_mono
        intro u
        apply lintegral_mono
        intro v
        simp only [F,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hE (T u v) (hT u v)]))
      _ = _ := (lintegral_congr (fun u ↦ lintegral_const_mul' _ (F u) ENNReal.ofReal_ne_top)).trans
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hw : (0:ℝ)<W := by exact_mod_cast hW
  by_cases hbad : x∈bad
  · have hI := lintegral_haar_pin_crossoverSourcePositiveFiniteCost_scaled hw x z (-z) (θ:=1/2) (by norm_num)
    have hb : crossoverSchurPinBulkOrbital l W a z D x ≤ ENNReal.ofReal (2*Real.pi)*J := by
      refine h₁.trans ((mul_le_mul' le_rfl ((lintegral_mono (fun u ↦
        lintegral_mono' (μ:=volume.restrict D) (ν:=volume) Measure.restrict_le_self (fun v ↦ le_rfl (a:=F u v)))).trans hI)).trans_eq ?_)
      change ENNReal.ofReal (Real.exp Q)*ENNReal.ofReal (Real.pi/(1/2)*Real.exp G) =
        ENNReal.ofReal (2*Real.pi)*ENNReal.ofReal (Real.exp (Q+G))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (by positivity),Real.exp_add]
      congr 1
      ring
    apply hb.trans
    apply le_add_of_nonneg_of_le zero_le
    apply mul_le_mul' le_rfl
    rw [indicator_of_mem hbad]
    dsimp only [J]
    rw [← ENNReal.ofReal_pow (show 0≤crossoverSchurPinBulkEnvelope A W x from Real.exp_nonneg _),← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_add (inv_pos.mpr hr).le (mul_nonneg hr.le (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hn := sq_nonneg (r*crossoverSchurPinBulkEnvelope A W x-1)
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_add,mul_inv_cancel₀ hr.ne']
    nlinarith only [hn,mul_nonneg hr.le (show 0≤crossoverSchurPinBulkEnvelope A W x from Real.exp_nonneg _)]
  · have hx (i) : ‖ginibreFramePhysicalPrefix x i‖ ≤ B := le_of_not_gt fun h ↦ hbad ⟨i,h⟩
    have hb : (∫⁻ u : U, ∫⁻ v in D, F u v ∂volume ∂complexUnitaryHaar (Fin 2)) ≤ ENNReal.ofReal r := by
      calc
        _ ≤ ∫⁻ _u : U, ENNReal.ofReal r ∂complexUnitaryHaar (Fin 2) := by
          apply lintegral_mono
          intro u
          refine (lintegral_mono (fun v ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))).trans hG
          have ht := crossoverSourcePositiveFiniteCost_rotatedSource_lower_height hw hB x hx u z (-z) v
          change -((1/2:ℝ)*crossoverSourcePositiveFiniteCost W (T u v) x) ≤ _
          linarith only [ht]
        _ = _ := by simp
    exact (h₁.trans ((mul_le_mul' hJ hb).trans_eq (mul_comm _ _))).trans (le_add_of_nonneg_right zero_le)

theorem exists_eventually_crossoverSchurPinBulkTrueDensity_tail_le
    (a : ℕ → ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) (z : ℂ) {p : ℝ} (hp : 0<p) :
    ∃ R : ℕ, ∀ᶠ n in atTop, (∫⁻ v in (closedBall (0:ℂ) (R:ℝ))ᶜ,
      crossoverSchurPinBulkTrueDensity (l n) (W n) (a n) z v) ≤ ENNReal.ofReal p := by
  let q n := ‖a n‖^2
  have hq n : 0≤q n := sq_nonneg _
  let μ n := ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
  obtain ⟨A,hA,hUpper⟩ := exists_crossoverSourcePositiveShiftedExponent_gaussian_reserve 1
  obtain ⟨η,C,hη,hC,hSize,hM⟩ := exists_trueFrame_crossoverSchurPinBulkEnvelope_sq q hA.le hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio
  let d := 1+C+2*Real.pi*(1+C)
  have hd : 0<d := by dsimp [d]; positivity
  let r := p/(2*d)
  have hr : 0<r := div_pos hp (by positivity)
  obtain ⟨B,hB,hh⟩ := exists_trueFrame_physicalPrefix_height_tube 1 q hq₀ hδ hδ' hq hBulk hQL
    l W hL hW hWide hτ hRatio (sq_pos_of_pos hr)
  obtain ⟨R,hG⟩ := exists_complex_gaussian_pin_tail (show 0<(B^2)⁻¹/2 by positivity) hr
  let D := (closedBall (0:ℂ) (R:ℝ))ᶜ
  let box n := ginibreFrameClippingBox (k:=1) (n:=l n) η
  let bad (n : ℕ) := {x : X[l n] | ∃ i, B<‖ginibreFramePhysicalPrefix x i‖}
  have hbad n : MeasurableSet (bad n) := by
    change MeasurableSet {x : X[l n] | ∃ i, B<‖ginibreFramePhysicalPrefix x i‖}
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion (fun i ↦ measurableSet_lt measurable_const (measurable_ginibreFramePhysicalPrefix i).norm)
  have hoff := tendsto_true_crossoverSchurPinBulkOrbital_offChart hδ hδ' hη hq₀ hτ a hBulk hQL z l W hL hW hWide hRatio
  refine ⟨R,?_⟩
  filter_upwards [hL.eventually_ge_atTop 2,hM,hh,hoff.eventually_le_const (ENNReal.ofReal_pos.mpr (half_pos hp))] with n hn hm hb ho
  rw [lintegral_crossoverSchurPinBulkTrueDensity_eq_orbital (hW n) (by omega : 3≤l n+1) (a n) z hδ hδ' (hBulk n)]
  let J (x : X[l n]) := ENNReal.ofReal (crossoverSchurPinBulkEnvelope A (W n) x)
  let t := ENNReal.ofReal r
  let s := ENNReal.ofReal (2*Real.pi)
  let m := ENNReal.ofReal C
  have hbox : MeasurableSet (box n) := measurableSet_ginibreFrameClippingBox η
  have hJ : Measurable J := (measurable_crossoverSchurPinBulkEnvelope _ _).ennreal_ofReal
  have hFirst : (∫⁻ x in box n, t*J x^2 ∂μ n) ≤ t*m := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hm
  have hBad : (∫⁻ x in box n, (bad n).indicator (fun _ ↦ ENNReal.ofReal r⁻¹) x ∂μ n) ≤ t := by
    refine (lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl)).trans ?_
    rw [lintegral_indicator (hbad n),lintegral_const,Measure.restrict_apply_univ]
    refine (mul_le_mul' le_rfl hb).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hr).le,show r⁻¹*r^2=r by field_simp]
  have hInside : (∫⁻ x in box n, crossoverSchurPinBulkOrbital (l n) (W n) (a n) z D x ∂μ n) ≤ t*m+s*(t+t*m) := by
    refine (setLIntegral_mono' hbox (fun x hx ↦ crossoverSchurPinBulkOrbital_regular_bound
      (hW n) hA.le (a n) z D x hB hr hG (fun T hT ↦ hUpper (by exact_mod_cast hW n) (a n)
        (le_of_sq_le_sq (by linarith only [hBulk n,hδ]) zero_le_one) T hT x (hSize n x hx)))).trans ?_
    change (∫⁻ x in box n, t*J x^2+s*((bad n).indicator (fun _ ↦ ENNReal.ofReal r⁻¹) x+t*J x^2) ∂μ n) ≤ _
    have htm : Measurable (fun x ↦ t*J x^2) := measurable_const.mul (hJ.pow_const 2)
    have him : Measurable ((bad n).indicator (fun _ ↦ ENNReal.ofReal r⁻¹)) := measurable_const.indicator (hbad n)
    rw [lintegral_add_left htm,lintegral_const_mul' s _ ENNReal.ofReal_ne_top,
      lintegral_add_left him]
    exact add_le_add hFirst (mul_le_mul' le_rfl (add_le_add hBad hFirst))
  have hout : (∫⁻ x in (box n)ᶜ, crossoverSchurPinBulkOrbital (l n) (W n) (a n) z D x ∂μ n) ≤ ENNReal.ofReal (p/2) := by
    refine (lintegral_mono (fun x ↦ ?_)).trans ho
    unfold crossoverSchurPinBulkOrbital
    rw [Measure.restrict_univ]
    exact lintegral_mono (fun _ ↦ lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl))
  rw [← lintegral_add_compl _ hbox]
  refine (add_le_add hInside hout).trans ?_
  have ht : t*m+s*(t+t*m) ≤ ENNReal.ofReal (p/2) := by
    dsimp only [t,s,m]
    rw [← ENNReal.ofReal_mul hr.le,← ENNReal.ofReal_add hr.le (mul_nonneg hr.le hC),
      ← ENNReal.ofReal_mul (by positivity : 0≤2*Real.pi),
      ← ENNReal.ofReal_add (mul_nonneg hr.le hC) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh : r*d=p/2 := by dsimp [r]; field_simp
    rw [← hh]
    dsimp only [d]
    linarith only [hr]
  exact (add_le_add ht le_rfl).trans_eq (by rw [← ENNReal.ofReal_add (half_pos hp).le (half_pos hp).le,add_halves])

end NHBandPoisson
