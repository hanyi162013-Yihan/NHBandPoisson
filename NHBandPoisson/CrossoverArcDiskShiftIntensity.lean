module

public import NHBandPoisson.CrossoverArcConditionalShift
public import NHBandPoisson.CrossoverArcScaledRootReadout
public import NHBandPoisson.CrossoverArcSpatialRotation

/-! The disk-shift intensity is the rescaled empirical disk count.
Moving the center is equivalent to changing the profile on the arc. -/

@[expose] public noncomputable section

open MeasureTheory Metric Polynomial Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W L : ℕ}
local notation "M" => BandMatrix W L

theorem crossoverRingArcPencilPolynomial_add_arcProfile (A : Finset (Fin L))
    (X : M) (a : Fin L→ℂ) (ε c : ℂ) :
    crossoverRingArcPencilPolynomial A X (fun i ↦ a i+if i∈A then c else 0) ε=
      (crossoverRingArcPencilPolynomial A X a ε).comp (Polynomial.X+Polynomial.C c) := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    eval_crossoverRingArcPencilPolynomial,eval_crossoverRingArcPencilPolynomial]
  have hDiag (i : Site W L) : (a i.1+(if i.1∈A then c else 0))+(if i.1∈A then z else 0)=
      a i.1+(if i.1∈A then z+c else 0) := by
    by_cases hi : i.1∈A <;> simp [hi,add_assoc,add_comm c z]
  simp only [hDiag]

theorem crossoverRingArcScaledRootSum_closedBall_eq_centered_profile
    (A : Finset (Fin L)) (X : M) (a : Fin L→ℂ) (ε : ℂ) {m : ℝ} (hm : 0 < m) (h : ℝ) (x : ℂ) :
    crossoverRingArcScaledRootSum A a ε m h ((closedBall x 1).indicator (fun _ ↦ 1)) X=
      crossoverRingArcScaledRootSum A (fun i ↦ a i+if i∈A then (m:ℂ)*x else 0) ε m h
        ((closedBall 0 1).indicator (fun _ ↦ 1)) X := by
  classical
  let p := crossoverRingArcPencilPolynomial A X a ε
  let a' (i : Fin L) := a i+if i∈A then (m:ℂ)*x else 0
  have hp : crossoverRingArcPencilPolynomial A X a' ε=p.comp (Polynomial.X+Polynomial.C ((m:ℂ)*x)) :=
    crossoverRingArcPencilPolynomial_add_arcProfile A X a ε ((m:ℂ)*x)
  unfold crossoverRingArcScaledRootSum crossoverRingArcRootSum
  congr 1
  change (∑' z : crossoverArcSimpleRoots p,(closedBall x 1).indicator (fun _ ↦ (1:ℝ≥0∞)) ((z:ℂ)/(m:ℂ))) =
    ∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a' ε),
      (closedBall (0:ℂ) 1).indicator (fun _ ↦ (1:ℝ≥0∞)) ((z:ℂ)/(m:ℂ))
  rw [hp]
  have he (u : ℂ) : u+-((m:ℂ)*x)∈crossoverArcSimpleRoots (p.comp (Polynomial.X+Polynomial.C ((m:ℂ)*x)))
      ↔ u∈crossoverArcSimpleRoots p := by
    simp [crossoverArcSimpleRoots,Polynomial.derivative_comp,Polynomial.eval_comp,add_assoc]
  let e : crossoverArcSimpleRoots p≃crossoverArcSimpleRoots (p.comp (Polynomial.X+Polynomial.C ((m:ℂ)*x))) :=
    (Equiv.addRight (-((m:ℂ)*x))).subtypeEquiv (fun u ↦ (he u).symm)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  have hE : (e z:ℂ)=(z:ℂ)-((m:ℂ)*x) := rfl
  have hPos : (m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hDist : (e z:ℂ)/(m:ℂ)=(z:ℂ)/(m:ℂ)-x := by
    rw [hE,sub_div,mul_comm (m:ℂ) x,mul_div_cancel_right₀ _ hPos]
  simp only [Set.indicator,mem_closedBall,dist_eq_norm,hDist,sub_zero]

theorem crossoverArcShiftedFiniteRootDensity_toReal_eq_scaledDiskMass
    (A : Finset (Fin L)) (X : M) (a : Fin L→ℂ) (ε : ℂ)
    (hp : (crossoverRingArcPencilPolynomial A X a ε).Separable)
    {m d : ℝ} (hm : 0 < m) (hd : 0<d) (u : ℂ) :
    (crossoverArcShiftedFiniteRootDensity m (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset u).toReal=
      (d/Real.pi)*(crossoverRingArcScaledRootSum A a ε m ((d*m^2)⁻¹)
        ((closedBall (u/(m:ℂ)) 1).indicator (fun _ ↦ 1)) X).toReal := by
  classical
  let S := (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset
  let g := (closedBall (u/(m:ℂ)) 1).indicator (fun _ ↦ (1:ℝ≥0∞))
  have hg (z : ℂ) : g z≠⊤ := by by_cases hz : z∈closedBall (u/(m:ℂ)) 1 <;> simp [g,hz]
  have hM (z : ℂ) : z/(m:ℂ)∈closedBall (u/(m:ℂ)) 1 ↔ z∈closedBall u m := by
    rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm,← sub_div,norm_div,Complex.norm_real,
      Real.norm_of_nonneg hm.le,div_le_iff₀ hm,one_mul]
  have hg' (z : ℂ) : (g (z/(m:ℂ))).toReal=if z∈closedBall u m then 1 else 0 := by
    simp only [g,Set.indicator,hM]
    split <;> simp
  change (crossoverArcShiftedFiniteRootDensity m S u).toReal=(d/Real.pi)*
    (crossoverRingArcScaledRootSum A a ε m ((d*m^2)⁻¹) g X).toReal
  rw [crossoverArcShiftedFiniteRootDensity_eq_diskCount,crossoverRingArcScaledRootSum_toReal_eq_sum
    A a ε m (by positivity) g hg X hp,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_natCast,hg',← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  field_simp [Real.pi_pos.ne',hm.ne',hd.ne']
  rfl

/-- The normalized one-point density of the randomly shifted arc,
extended as a measurable function on all matrices. -/
def crossoverRingArcDiskShiftIntensity (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (m d : ℝ) (p : M × ℂ) : ℝ :=
  (d/Real.pi)*(crossoverRingArcScaledRootSum A a ε m ((d*m^2)⁻¹)
    ((closedBall (p.2/(m:ℂ)) 1).indicator (fun _ ↦ 1)) p.1).toReal

theorem crossoverRingArcDiskShiftIntensity_rotateRingBlocks [NeZero L]
    (t : Fin L) (A : Finset (Fin L)) (a : Fin L → ℂ) (ε : ℂ)
    (m d : ℝ) (X : M) (u : ℂ) :
    crossoverRingArcDiskShiftIntensity (crossoverArcRotateSet t A) a ε m d (X,u) =
      crossoverRingArcDiskShiftIntensity A (fun i ↦ a (i+t)) ε m d (rotateRingBlocks t X,u) := by
  unfold crossoverRingArcDiskShiftIntensity crossoverRingArcScaledRootSum crossoverRingArcRootSum
  rw [crossoverRingArcPencilPolynomial_rotateRingBlocks]
  have ha : (fun i : Fin L ↦ a (i-t+t))=a := funext (fun i ↦ congrArg a (sub_add_cancel i t))
  rw [ha]

theorem measurable_crossoverRingArcDiskShiftIntensity (A : Finset (Fin L)) (a : Fin L→ℂ)
    (ε : ℂ) (m d : ℝ) : Measurable (crossoverRingArcDiskShiftIntensity (W:=W) A a ε m d) := by
  let F : ℂ × (M × ℂ) →L[ℂ] ℂ × M := (ContinuousLinearMap.fst ℂ ℂ (M × ℂ)).prod
    ((ContinuousLinearMap.fst ℂ M ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (M × ℂ)))
  let p (x : M × ℂ) := crossoverRingArcPencilPolynomial A x.1 a ε
  have hAnalytic (z : ℂ × (M × ℂ)) : AnalyticAt ℂ (fun u : ℂ × (M × ℂ) ↦ (p u.2).eval u.1) z :=
    (analyticAt_eval_crossoverRingArcPencil_joint A a ε (F z)).comp (F.analyticAt z)
  let g (z : ℂ × (M × ℂ)) := (closedBall (z.2.2/(m:ℂ)) 1).indicator (fun _ ↦ (1:ℝ≥0∞)) (z.1/(m:ℂ))
  have hg : Measurable g := by
    let D := {z : ℂ × (M × ℂ) | dist (z.1/(m:ℂ)) (z.2.2/(m:ℂ))≤1}
    have hD : MeasurableSet D := measurableSet_le ((measurable_fst.div_const _).dist
      (measurable_snd.snd.div_const _)) measurable_const
    exact (measurable_const.indicator hD : Measurable (D.indicator (fun _ ↦ (1:ℝ≥0∞))))
  let hBorel : BorelSpace (M × ℂ) := inferInstance
  have hS := @measurable_crossoverArcSimpleRootSum (M × ℂ) _ _ _ _ _ _ hBorel p hAnalytic g hg
  exact measurable_const.mul (measurable_const.mul hS).ennreal_toReal

theorem ae_crossoverRingArcDiskShiftIntensity_eq_density (hW : 0<W)
    (A : Finset (Fin L)) (a : Fin L→ℂ) {ε : ℂ} (hε : ε≠0) {m d : ℝ} (hm : 0 < m) (hd : 0<d) :
    ∀ᵐ X ∂matrixLaw W L,∀ u : ℂ,crossoverRingArcDiskShiftIntensity A a ε m d (X,u)=
      (crossoverArcShiftedFiniteRootDensity m (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset u).toReal := by
  filter_upwards [ae_crossoverRingArcPencilPolynomial_separable hW A a hε] with X hp
  intro u
  exact (crossoverArcShiftedFiniteRootDensity_toReal_eq_scaledDiskMass A X a ε hp hm hd u).symm

theorem crossoverRingArcDiskShiftIntensity_bounds
    (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ) {m d : ℝ} (hm : 0 < m) (hd : 0<d) (p : M × ℂ) :
    0≤crossoverRingArcDiskShiftIntensity A a ε m d p ∧
      crossoverRingArcDiskShiftIntensity A a ε m d p≤(W*A.card:ℕ)/(Real.pi*m^2) := by
  let g := (closedBall (p.2/(m:ℂ)) 1).indicator (fun _ ↦ (1:ℝ≥0∞))
  let h := (d*m^2)⁻¹
  let N := crossoverRingArcScaledRootSum A a ε m h g p.1
  have hN : N≤ENNReal.ofReal h*(W*A.card:ℕ) := by
    unfold N crossoverRingArcScaledRootSum
    apply mul_le_mul' le_rfl
    refine (crossoverRingArcRootSum_le_card_mul A a ε _ p.1 (C:=1) (fun z ↦ ?_)).trans_eq ?_
    · by_cases hz : z/(m:ℂ)∈closedBall (p.2/(m:ℂ)) 1 <;> simp [g,hz]
    · rw [mul_one,Nat.cast_mul]
  have hTop : ENNReal.ofReal h*((W*A.card:ℕ):ℝ≥0∞)≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top (W*A.card))
  have hBound := ENNReal.toReal_mono hTop hN
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0≤h by unfold h; positivity),ENNReal.toReal_natCast] at hBound
  change 0≤d/Real.pi*N.toReal ∧ d/Real.pi*N.toReal≤_
  refine ⟨mul_nonneg (div_nonneg hd.le Real.pi_pos.le) ENNReal.toReal_nonneg,
    (mul_le_mul_of_nonneg_left hBound (div_nonneg hd.le Real.pi_pos.le)).trans_eq ?_⟩
  unfold h
  field_simp [Real.pi_pos.ne',hm.ne',hd.ne']

end NHBandPoisson
