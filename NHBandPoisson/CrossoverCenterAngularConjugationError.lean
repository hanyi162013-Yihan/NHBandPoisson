module

public import NHBandPoisson.CrossoverCenterAngularQuadraticStability
public import NHBandPoisson.CrossoverCenterPhysicalAngularReadout
public import NHBandPoisson.CrossoverCyclicLagTannery
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! Sitewise conjugation changes the angular quadratic term by at most
a constant times the cyclic displacement per step and the chart energy. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {k : ℕ}
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

private theorem norm_unitary_conjugate_sub_le (u v : G[k]) (Y : M[k]) :
    ‖u.val*Y*u.valᴴ-v.val*Y*v.valᴴ‖≤2*‖u.val-v.val‖*‖Y‖ := by
  have hu : ‖u.val‖=1 := CStarRing.norm_coe_unitary u
  have hv : ‖v.val‖=1 := CStarRing.norm_coe_unitary v
  have hv' : ‖v.valᴴ‖=1 := by rw [← Matrix.star_eq_conjTranspose,norm_star,hv]
  have hAdj : ‖u.valᴴ-v.valᴴ‖=‖u.val-v.val‖ := by rw [← Matrix.conjTranspose_sub,← Matrix.star_eq_conjTranspose,norm_star]
  rw [show u.val*Y*u.valᴴ-v.val*Y*v.valᴴ=
    u.val*Y*(u.valᴴ-v.valᴴ)+(u.val-v.val)*Y*v.valᴴ by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (‖u.val‖*‖Y‖)*‖u.valᴴ-v.valᴴ‖+(‖u.val-v.val‖*‖Y‖)*‖v.valᴴ‖ := by
      exact add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    _ = _ := by rw [hu,hv',hAdj]; ring

private theorem norm_trace_le_rank_mul_l2 (A : M[k]) :
    ‖A.trace‖≤((k+1:ℕ):ℝ)*‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i : Fin (k+1),‖A i i‖)≤∑ _i : Fin (k+1),‖A‖ := Finset.sum_le_sum fun i _ ↦ by
      let v : EuclideanSpace ℂ (Fin (k+1)) := PiLp.single 2 i 1
      have hv : ‖v‖=1 := by simp [v,PiLp.norm_single]
      have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin (k+1)) ℂ).symm (A *ᵥ ⇑v)) i).trans
        (A.l2_opNorm_mulVec v)
      rw [hv,mul_one] at h
      simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using h
    _ = _ := by simp [nsmul_eq_mul]

theorem norm_trace_unitary_conjugate_pair_sub_le (u v : G[k]) (X Y : M[k]) :
    ‖((u.val*X*u.valᴴ)*(v.val*Y*v.valᴴ)).trace-(X*Y).trace‖≤
      ((k+1:ℕ):ℝ)*‖X‖*(2*‖u.val-v.val‖*‖Y‖) := by
  have hTr : ((u.val*X*u.valᴴ)*(u.val*Y*u.valᴴ)).trace=(X*Y).trace := by
    rw [show (u.val*X*u.valᴴ)*(u.val*Y*u.valᴴ)=u.val*(X*(u.valᴴ*u.val)*Y)*u.valᴴ by noncomm_ring,
      complexUnitary_conjTranspose_mul,Matrix.mul_one,Matrix.trace_mul_comm,
      ← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]
  have hNorm : ‖u.val*X*u.valᴴ‖≤‖X‖ := by
    have h := (norm_mul_le (u.val*X) u.valᴴ).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le u.val X) (norm_nonneg _))
    simpa only [← Matrix.star_eq_conjTranspose,norm_star,CStarRing.norm_coe_unitary,one_mul,mul_one] using h
  rw [← hTr,← Matrix.trace_sub,← Matrix.mul_sub]
  refine (norm_trace_le_rank_mul_l2 _).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hNorm (norm_unitary_conjugate_sub_le v u Y |>.trans_eq (by rw [norm_sub_rev]; ring))
      (norm_nonneg _) (norm_nonneg _))) (show 0≤((k+1:ℕ):ℝ) by positivity)

private theorem summable_cyclicLagDistance_mul_geometric {q : ℝ} (hq : 0≤q) (hq₁ : q<1) :
    Summable (fun j : ℤ ↦ (j.natAbs:ℝ)*q^j.natAbs) := by
  have hq' : ‖q‖<1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hq]
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 hq'
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.natAbs_natCast,Int.natAbs_neg,pow_one] using h

private theorem sum_cyclicBlockDistance_mul_geometric_le {l : ℕ} {q : ℝ} (hq : 0≤q) (hq₁ : q<1) :
    (∑ j : Fin (l+1),(cyclicBlockDistance j 0:ℝ)*q^cyclicBlockDistance j 0)≤
      ∑' j : ℤ,(j.natAbs:ℝ)*q^j.natAbs := by
  let t := crossoverCyclicLagRepresentative (L:=l+1)
  have ht : Function.Injective t := fun _ _ h ↦ by
    simpa only [t,crossoverCyclicLagRepresentative_cast] using congrArg (Int.cast : ℤ→Fin (l+1)) h
  have hSum := (summable_cyclicLagDistance_mul_geometric hq hq₁).sum_le_tsum
    (Finset.univ.image t) (fun j _ ↦ by positivity)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ ht h)] at hSum
  simpa only [t,crossoverCyclicLagRepresentative_natAbs] using hSum

set_option maxHeartbeats 7200000 in
theorem exists_norm_crossoverCenterAngularQuadraticCoefficient_siteConjugate_sub_le (k : ℕ) :
    ∃ C≥0,∀ (l : ℕ),3≤l+1 →
      ∀ (u : Fin (l+1)→G[k]) (Y : Fin (l+1)→M[k]) (e : ℝ),0≤e →
      (∀ i j,‖(u i).val-(u j).val‖≤e*(cyclicBlockDistance i j:ℝ)) →
      ‖crossoverCenterAngularQuadraticCoefficient (fun i ↦ (u i).val*Y i*(u i).valᴴ)-
        crossoverCenterAngularQuadraticCoefficient Y‖≤C*e*(∑ i,‖Y i‖^2) := by
  obtain ⟨A,q,hA,hq,hq₁,hCoeff⟩ := exists_crossoverCenterAngularTraceLogLag_geometric
  let T := ∑' j : ℤ,(j.natAbs:ℝ)*q^j.natAbs
  have hT : 0≤T := tsum_nonneg fun _ ↦ by positivity
  refine ⟨((k+1:ℕ):ℝ)^2*A*T,by positivity,?_⟩
  intro l hl u Y e he hU
  let lY (i : Fin (l+1)) : M[k] := (u i).val*Y i*(u i).valᴴ
  let d (h : Fin (l+1)) := cyclicBlockDistance h 0
  let E := ∑ i,‖Y i‖^2
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let F (i j : Fin (l+1)) := (lY i*lY j).trace-(Y i*Y j).trace
  have hPair (i h : Fin (l+1)) :
      ‖F i (i+h)‖≤(2*((k+1:ℕ):ℝ)*e*(d h:ℝ))*(‖Y i‖*‖Y (i+h)‖) := by
    have hd : cyclicBlockDistance i (i+h)=d h := by
      change _=cyclicBlockDistance h 0
      rw [cyclicBlockDistance_comm h 0]
      simp only [cyclicBlockDistance,add_comm i h,add_sub_cancel_right,sub_zero]
    refine (norm_trace_unitary_conjugate_pair_sub_le (u i) (u (i+h)) (Y i) (Y (i+h))).trans ?_
    have hdisp := hU i (i+h)
    rw [hd] at hdisp
    calc
      _ ≤ ((k+1:ℕ):ℝ)*‖Y i‖*(2*(e*(d h:ℝ))*‖Y (i+h)‖) := by gcongr
      _ = _ := by ring
  have hEnergy (h : Fin (l+1)) : (∑ i,‖Y i‖*‖Y (i+h)‖)≤E := by
    have hShift : (∑ i,‖Y (i+h)‖^2)=E :=
      Equiv.sum_comp (Equiv.addRight h) (fun i ↦ ‖Y i‖^2)
    have hP (i : Fin (l+1)) : ‖Y i‖*‖Y (i+h)‖≤(‖Y i‖^2+‖Y (i+h)‖^2)/2 := by
      nlinarith only [sq_nonneg (‖Y i‖-‖Y (i+h)‖)]
    calc
      _ ≤ ∑ i,(‖Y i‖^2+‖Y (i+h)‖^2)/2 := Finset.sum_le_sum fun i _ ↦ hP i
      _ = E := by rw [← Finset.sum_div,Finset.sum_add_distrib,hShift]; unfold E; ring
  have hLag (h : Fin (l+1)) : ‖∑ i,F i (i+h)‖≤(2*((k+1:ℕ):ℝ)*e*(d h:ℝ))*E := by
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hPair i h)).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hEnergy h) (by positivity))
  change ‖crossoverCenterAngularQuadraticCoefficient lY-crossoverCenterAngularQuadraticCoefficient Y‖≤_
  unfold crossoverCenterAngularQuadraticCoefficient
  rw [crossoverEdgeTraceLogCoefficient_center_angular_eq_lag,
    crossoverEdgeTraceLogCoefficient_center_angular_eq_lag,← mul_sub,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,← Finset.sum_sub_distrib]
  change ‖(((k+1:ℕ):ℂ)/2)*(∑ h, crossoverCenterAngularTraceLogLag h*∑ i,F i (i+h))‖≤_
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_ofNat]
  have hB : ‖∑ h, crossoverCenterAngularTraceLogLag h*∑ i,F i (i+h)‖≤
      (A*(2*((k+1:ℕ):ℝ)*e)*E)*T := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ h,(A*q^d h)*((2*((k+1:ℕ):ℝ)*e*(d h:ℝ))*E) := by
        apply Finset.sum_le_sum
        intro h _
        rw [norm_mul]
        exact mul_le_mul (hCoeff l hl h) (hLag h) (norm_nonneg _) (by positivity)
      _ = (A*(2*((k+1:ℕ):ℝ)*e)*E)*(∑ h,(d h:ℝ)*q^d h) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ ↦ by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_cyclicBlockDistance_mul_geometric_le hq.le hq₁) (by positivity)
  exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)

theorem norm_sub_le_cyclicBlockDistance_mul_of_neighbor
    {E : Type*} [NormedAddCommGroup E] {l : ℕ} (f : Fin (l+1)→E)
    (e : ℝ) (h : ∀ i,‖f (finRotate (l+1) i)-f i‖≤e)
    (i j : Fin (l+1)) :
    ‖f i-f j‖≤e*(cyclicBlockDistance i j:ℝ) := by
  have hNat (m : ℕ) (a : Fin (l+1)) : ‖f (a+(m:Fin (l+1)))-f a‖≤e*(m:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hNext : a+(m.succ:ℕ)=finRotate (l+1) (a+(m:Fin (l+1))) := by
        simp only [finRotate_apply,Nat.cast_succ,add_assoc]
      change ‖f (a+(m.succ:ℕ))-f a‖≤_
      rw [hNext]
      have hb := (norm_sub_le_norm_sub_add_norm_sub (f (finRotate (l+1) (a+(m:Fin (l+1))))) (f (a+(m:Fin (l+1)))) (f a)).trans
        (add_le_add (h _) ih)
      exact hb.trans_eq (by push_cast; ring)
  let t := crossoverCyclicLagRepresentative (j-i)
  have ht : (t:Fin (l+1))=j-i := crossoverCyclicLagRepresentative_cast _
  have hLength : t.natAbs=cyclicBlockDistance i j := by
    dsimp only [t]
    rw [crossoverCyclicLagRepresentative_natAbs,cyclicBlockDistance_comm (j-i) 0]
    simp only [cyclicBlockDistance,sub_zero]
  have heq : i+(t:Fin (l+1))=j := by rw [ht]; abel
  rw [← hLength]
  cases hT : t with
  | ofNat m =>
    have ha : i+(m:Fin (l+1))=j := by
      rw [hT] at heq
      change i+((m:ℤ):Fin (l+1))=j at heq
      simpa only [Int.cast_natCast] using heq
    change ‖f i-f j‖≤e*(m:ℝ)
    rw [norm_sub_rev,← ha]
    exact hNat m i
  | negSucc m =>
    have ha : j+((m+1:ℕ):Fin (l+1))=i := by
      rw [hT,Int.cast_negSucc] at heq
      rw [← heq]
      simp only [Nat.cast_succ,add_assoc,neg_add_cancel,add_zero]
    simpa only [ha,hT,Int.natAbs_negSucc] using hNat (m+1) j

theorem exists_norm_crossoverCenterPhysicalTraceLogQuadratic_leftLog_sub_le (k : ℕ) :
    ∃ C≥0,∀ (l : ℕ),3≤l+1 →
      ∀ (x : Fin (l+1)→HermitianMatrixCoordinates (k+1)) (a : G[k])
        (Z : Fin (l+1)×(Fin (k+1)×Fin (k+1))→ℝ) (e : ℝ),0≤e →
      let γ := crossoverCompactDecodedChartIncrements Z
      ginibreOrderedFinProduct γ=1 → (∀ i,‖(γ i).val-1‖≤e) →
      ‖crossoverCenterPhysicalTraceLogQuadratic x (crossoverCenterPhysicalAngularLog a Z)-
        crossoverCenterPhysicalTraceLogQuadratic x (ginibreCyclicCoordinateMatrix Z)‖≤
        C*e*(∑ i,‖ginibreCyclicCoordinateMatrix Z i‖^2) := by
  obtain ⟨C,hC,H⟩ := exists_norm_crossoverCenterAngularQuadraticCoefficient_siteConjugate_sub_le k
  refine ⟨C,hC,?_⟩
  intro l hl x a Z e he γ hc hStep
  let u := ginibreClosedHeightReadout a γ
  have hNext (i : Fin (l+1)) : ‖(u (finRotate (l+1) i)).val-(u i).val‖≤e := by
    rw [show u (finRotate (l+1) i)=u i*γ i from ginibreClosedHeightReadout_rotate a γ hc i]
    change ‖(u i).val*(γ i).val-(u i).val‖≤e
    rw [show (u i).val*(γ i).val-(u i).val=(u i).val*((γ i).val-1) by
      rw [Matrix.mul_sub,Matrix.mul_one],CStarRing.norm_coe_unitary_mul]
    exact hStep i
  have hDist := fun i j ↦ norm_sub_le_cyclicBlockDistance_mul_of_neighbor
    (fun i ↦ (u i).val) e hNext i j
  have hEq : crossoverCenterPhysicalTraceLogQuadratic x (crossoverCenterPhysicalAngularLog a Z)-
      crossoverCenterPhysicalTraceLogQuadratic x (ginibreCyclicCoordinateMatrix Z)=
      crossoverCenterAngularQuadraticCoefficient (crossoverCenterPhysicalAngularLog a Z)-
      crossoverCenterAngularQuadraticCoefficient (ginibreCyclicCoordinateMatrix Z) := by
    rw [crossoverCenterPhysicalTraceLogQuadratic_split,crossoverCenterPhysicalTraceLogQuadratic_split]
    change (_+_+crossoverCenterPhysicalMixedTraceLog x (crossoverCenterPhysicalAngularLog a Z))-
      (_+_+crossoverCenterPhysicalMixedTraceLog x (ginibreCyclicCoordinateMatrix Z))=_
    rw [crossoverCenterPhysicalMixedTraceLog_leftLog]
    ring
  rw [hEq]
  exact H l hl u (ginibreCyclicCoordinateMatrix Z) e he hDist

end NHBandPoisson
