module

public import NHBandPoisson.CompanionIntegratedCount
public import NHBandPoisson.CompanionDerivativePoles
public import NHBandPoisson.MeromorphicLogDerivativeMass
public import NHBandPoisson.JensenDivisorMass

/-! The deterministic companion-count estimate used for Lemma 5.2. -/

@[expose] public section

open MeasureTheory Metric Set MeromorphicOn
open scoped ENNReal BigOperators Classical

namespace NHBandPoisson

set_option maxHeartbeats 1750000 in
private theorem lintegral_logarithmicDerivativeSize_le {f : ℂ → ℂ}
    (hM : Meromorphic f) (p : Finset ℂ)
    (hPoles : ∀ w : ℂ, (((if w∈p then (-1:ℤ) else 0):ℤ):WithTop ℤ)≤meromorphicOrderAt f w)
    (hN : ∃ w, meromorphicOrderAt (deriv f) w≠⊤)
    (c : ℂ) {R : ℝ} (hR : 0<R) :
    let K := 2/(Real.pi*Real.log (15/13))
    let D := (216012:ℝ)*Real.pi
    let L := ∫⁻ w in ball c (4*R), ENNReal.ofReal |Real.log ‖deriv f w‖|
    let N := ((p.filter (fun w ↦ w∈closedBall c (4*R))).card:ℝ≥0∞)
    (∫⁻ w in ball c (5*R/2), logarithmicDerivativeSize f w)≤
      ENNReal.ofReal ((3000+D*K)/R)*L+ENNReal.ofReal (4*D*R)*N := by
  intro K D L N
  let U := closedBall c (3*R)
  let d := divisor (deriv f) U
  let t := (d.finiteSupport (isCompact_closedBall c (3*R))).toFinset
  let m := ∑ u ∈ t, |(d u:ℝ)|
  let M := ENNReal.ofReal m
  let B := ENNReal.ofReal (3000/R)
  let Q := ENNReal.ofReal (72*Real.pi*R^2)
  let S := ENNReal.ofReal (12*Real.pi*R)
  have hK : 0<K := by unfold K; positivity [Real.log_pos (by norm_num : (1:ℝ)<15/13)]
  have hD : 0<D := by unfold D; positivity
  have hM₀ : 0≤m := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hLog : (∫⁻ w in ball c (3*R), ENNReal.ofReal |Real.log ‖deriv f w‖|)≤L :=
    lintegral_mono' (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl) le_rfl
  have hMass : M≤ENNReal.ofReal (K/R^2)*L+4*N := by
    have hJ := divisorAbsMass_le_logMass_and_poles (measurable_deriv f) hM.deriv c hR
    have hP := neg_divisorMass_deriv_le_of_simplePoles hM p hPoles hN c (4*R)
    let V := closedBall c (4*R)
    let J := divisor (deriv f) V
    let s := (J.finiteSupport (isCompact_closedBall c (4*R))).toFinset
    let P := ∑ u ∈ s, max 0 (-(J u:ℝ))
    let n := (p.filter (fun w ↦ w∈V)).card
    change M≤ENNReal.ofReal (K/R^2)*L+ENNReal.ofReal (2*P) at hJ
    change P≤2*(n:ℝ) at hP
    refine hJ.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ ENNReal.ofReal (4*(n:ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
  have hLocal := lintegral_logDeriv_le_log_and_divisorMass hM.deriv hN c
    (show 0<5*R/2 by positivity) (show 5*R/2<3*R by linarith)
  let C := (Real.pi*(5*R/2)^2)/(9*Real.pi*((3*R-5*R/2)/2)^3/64)
  have hC : C≤3000/R := by
    have he : C=(25600/9)/R := by unfold C; field_simp [hR.ne',Real.pi_ne_zero]; ring
    rw [he]
    exact div_le_div_of_nonneg_right (by norm_num) hR.le
  have hC₁ : ENNReal.ofReal (8*Real.pi*(3*R)^2*m)=Q*M := by
    rw [← ENNReal.ofReal_mul (by positivity : 0≤72*Real.pi*R^2)]
    congr 1
    ring
  have hC₂ : ENNReal.ofReal (4*Real.pi*(3*R)*m)=S*M := by
    rw [← ENNReal.ofReal_mul (by positivity : 0≤12*Real.pi*R)]
    congr 1
    ring
  simp only [logDeriv,Pi.div_apply,norm_div] at hLocal
  change (∫⁻ w in ball c (5*R/2), logarithmicDerivativeSize f w)≤
    ENNReal.ofReal C*((∫⁻ w in ball c (3*R), ENNReal.ofReal |Real.log ‖deriv f w‖|)+
      ENNReal.ofReal (8*Real.pi*(3*R)^2*m))+ENNReal.ofReal (4*Real.pi*(3*R)*m) at hLocal
  rw [hC₁,hC₂] at hLocal
  have he : B*Q+S=ENNReal.ofReal (D*R) := by
    unfold B Q S D
    rw [← ENNReal.ofReal_mul (by positivity : 0≤3000/R),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  calc
    _ ≤ B*(L+Q*M)+S*M := hLocal.trans
      (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) (add_le_add hLog le_rfl)) le_rfl)
    _ = B*L+ENNReal.ofReal (D*R)*M := by
      rw [mul_add,← mul_assoc,add_assoc,← add_mul,he]
    _ ≤ B*L+ENNReal.ofReal (D*R)*(ENNReal.ofReal (K/R^2)*L+4*N) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hMass zero_le)
    _ = _ := by
      rw [mul_add,← mul_assoc (ENNReal.ofReal (D*R)),← add_assoc,← add_mul,← mul_assoc]
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity : 0≤D*R),
        ← ENNReal.ofReal_mul (by positivity : 0≤D*R),
        ← ENNReal.ofReal_add (by positivity : 0≤3000/R) (by positivity)]
      have h₁ : 3000/R+(D*R)*(K/R^2)=(3000+D*K)/R := by field_simp
      have h₂ : D*R*4=4*D*R := by ring
      rw [h₁,h₂]

set_option maxHeartbeats 1600000 in
/-- Jensen's formula and the logarithmic derivative estimate control
the number of other preimages near a base point, integrated over the base disk. -/
theorem exists_companionCount_integrated_bound :
    ∃ C>0, ∀ {f : ℂ → ℂ}, Measurable f → Meromorphic f → ∀ (p : Finset ℂ),
      (∀ w : ℂ, (((if w∈p then (-1:ℤ) else 0):ℤ):WithTop ℤ)≤meromorphicOrderAt f w) →
      (∃ w, meromorphicOrderAt (deriv f) w≠⊤) →
      ∀ (s : Set ℂ), s.Finite → ∀ (c : ℂ) {R r : ℝ}, 0<r → 8*r≤R →
      (∀ z∈ball c (5*R/2), z∉s → AnalyticAt ℂ f z ∧ deriv f z≠0) →
      ∀ (n : ℂ → ℕ), Measurable n →
      (∀ x∈ball c (2*R), x∉s →
        n x≤{w : ℂ | w∈closedBall x (2*r) ∧ w≠x ∧ AnalyticAt ℂ f w ∧ f w=f x}.ncard) →
      (∫⁻ x in ball c (2*R), (n x:ℝ≥0∞))≤
        ENNReal.ofReal C*(ENNReal.ofReal (r/R)*(∫⁻ w in ball c (4*R), ENNReal.ofReal |Real.log ‖deriv f w‖|)+
          ENNReal.ofReal (r*R)*((p.filter fun w ↦ w∈closedBall c (4*R)).card:ℝ≥0∞)) := by
  classical
  let K := 2/(Real.pi*Real.log (15/13))
  let D := (216012:ℝ)*Real.pi
  let C₁ := (4:ℝ)*(3000+D*K)
  let C₂ := 16*D+32*Real.pi
  let C := (C₁+C₂)/Real.log 2
  have hK : 0<K := by unfold K; positivity [Real.log_pos (by norm_num : (1:ℝ)<15/13)]
  have hD : 0<D := by unfold D; positivity
  have h₁ : 0<C₁ := by unfold C₁; positivity
  have h₂ : 0<C₂ := by unfold C₂; positivity
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro f hf hM p hPoles hN s hs c R r hr hS hGood n hn hCount
  have hR : 0<R := (show 0<8*r by positivity).trans_le hS
  let L := ∫⁻ w in ball c (4*R), ENNReal.ofReal |Real.log ‖deriv f w‖|
  let N := ((p.filter (fun w ↦ w∈closedBall c (4*R))).card:ℝ≥0∞)
  let F := ∫⁻ x in ball c (2*R), (n x:ℝ≥0∞)
  let A := ENNReal.ofReal (r/R)*L
  let B := ENNReal.ofReal (r*R)*N
  have hE := lintegral_companionCount_mul_log_two_le hf hM p hPoles s hs c hr
    (show 2*R+4*r≤5*R/2 by linarith) hGood n hn hCount
  have hGrad := lintegral_logarithmicDerivativeSize_le hM p hPoles hN c hR
  have hPoleCount : ((p.filter fun w ↦ w∈closedBall c (5*R/2)).card:ℝ≥0∞)≤N := by
    change ((p.filter fun w ↦ w∈closedBall c (5*R/2)).card:ℝ≥0∞)≤
      ((p.filter fun w ↦ w∈closedBall c (4*R)).card:ℝ≥0∞)
    exact_mod_cast (Finset.card_le_card (s := p.filter fun w ↦ w∈closedBall c (5*R/2))
      (t := p.filter fun w ↦ w∈closedBall c (4*R))
      (fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
        closedBall_subset_closedBall (by linarith) (Finset.mem_filter.mp hw).2⟩))
  have hMass : F*ENNReal.ofReal (Real.log 2)≤ENNReal.ofReal (C₁+C₂)*(A+B) := by
    refine hE.trans ?_
    calc
      _ ≤ ENNReal.ofReal (4*r)*(ENNReal.ofReal ((3000+D*K)/R)*L+ENNReal.ofReal (4*D*R)*N)+
        N*ENNReal.ofReal (32*Real.pi*r*R) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hGrad zero_le)
        refine mul_le_mul' hPoleCount (ENNReal.ofReal_le_ofReal ?_)
        have hRr : r≤R := by linarith
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRr hr.le)
          (show 0≤32*Real.pi by positivity)]
      _ = ENNReal.ofReal C₁*A+ENNReal.ofReal C₂*B := by
        unfold A B C₁ C₂
        rw [mul_add,← mul_assoc (ENNReal.ofReal (4*r)),← mul_assoc (ENNReal.ofReal (4*r)),
          add_assoc,mul_comm N,← add_mul,
          ← ENNReal.ofReal_mul (by positivity : 0≤4*r),← ENNReal.ofReal_mul (by positivity : 0≤4*r),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← mul_assoc (ENNReal.ofReal (4*(3000+D*K))),
          ← mul_assoc (ENNReal.ofReal (16*D+32*Real.pi)),
          ← ENNReal.ofReal_mul (by positivity : 0≤4*(3000+D*K)),
          ← ENNReal.ofReal_mul (by positivity : 0≤16*D+32*Real.pi)]
        have hEq₁ : 4*r*((3000+D*K)/R)=4*(3000+D*K)*(r/R) := by ring
        have hEq₂ : 4*r*(4*D*R)+32*Real.pi*r*R=(16*D+32*Real.pi)*(r*R) := by ring
        rw [hEq₁,hEq₂]
      _ ≤ _ := by
        rw [mul_add]
        apply add_le_add <;> apply mul_le_mul_of_nonneg_right _ zero_le <;>
          apply ENNReal.ofReal_le_ofReal <;> linarith
  have hCeq : ENNReal.ofReal (C₁+C₂) = ENNReal.ofReal C*ENNReal.ofReal (Real.log 2) := by
    rw [← ENNReal.ofReal_mul (by unfold C; positivity)]
    congr 1
    unfold C
    field_simp
  rw [hCeq,mul_right_comm] at hMass
  exact (ENNReal.mul_le_mul_iff_left (by positivity : ENNReal.ofReal (Real.log 2)≠0)
    ENNReal.ofReal_ne_top).mp hMass

end NHBandPoisson
