module

public import NHBandPoisson.CrossoverBulkOpenAngularSource
public import NHBandPoisson.CrossoverBulkAngularDefectPrecision

/-! The radial prefactor on intact pairs is bounded in the bulk angular
Gaussian units, with an endpoint cost where a run is interrupted. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 3900000 in
theorem exists_abs_trace_re_bulkAngularInverse_sub_one_le (hk : 0<k) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (X Y : M), X.IsHermitian → Y.IsHermitian →
      let r := max (ginibreMatrixOperatorNorm X) (ginibreMatrixOperatorNorm Y)
      r≤δ → IsUnit (ginibreOrdinaryAngularSiteMatrix X Y).det ∧
        |((ginibreOrdinaryAngularSiteMatrix X Y)⁻¹-1).trace.re|≤C*r^2 := by
  obtain ⟨δ,C,hδ,hC,H⟩ := exists_norm_ginibreAngularInverse_sub_linear_le hk
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  refine ⟨δ,(k:ℝ)*C,hδ,mul_pos hk' hC,?_⟩
  intro X Y hX hY r hr
  let L := ginibreAngularDevLinear X Y
  let Γ := ginibreOrdinaryAngularSiteMatrix X Y
  have hr₀ : 0≤r := by
    open scoped Matrix.Norms.Operator in
      exact (norm_nonneg X).trans (le_max_left _ _)
  obtain ⟨hdet,hR,_⟩ := H X Y r hr₀ hr (le_max_left _ _) (le_max_right _ _)
  change ‖Γ⁻¹-1+L‖≤C*r^2 at hR
  have hLin : L.trace.re=0 := by
    have hIm := ginibreHermitian_trace_im_eq_zero (X-Y) (hX.sub hY)
    unfold L ginibreAngularDevLinear
    rw [Matrix.trace_smul,smul_eq_mul,Complex.mul_re,hIm,mul_zero,sub_zero]
    norm_num [Complex.div_re]
  refine ⟨hdet,?_⟩
  have hTr : (Γ⁻¹-1+L).trace.re=(Γ⁻¹-1).trace.re := by
    simp only [Matrix.trace_add,Complex.add_re,hLin,add_zero]
  rw [← hTr]
  exact ((Complex.abs_re_le_norm _).trans (norm_trace_le_card_mul_entrywise_norm _)).trans
    ((mul_le_mul_of_nonneg_left hR hk'.le).trans_eq (by ring))

def crossoverBulkCenteredRadialAngularSiteWeight {l : ℕ} (n : ℕ) (z : F→ℂ) (a : ℂ)
    (Y : J[l]→U) (i : J[l]) : ℝ :=
  ‖(ginibreRingRadialAngularFactor Y i).det‖^n *
    Real.exp (((k+n:ℕ):ℝ)*((ginibreRingRadialShift z Y i).trace.re-(k:ℝ)*‖a‖^2))

set_option maxHeartbeats 6700000 in
theorem exists_crossoverBulkCenteredRadialAngularSiteWeight_intact_le (hk : 0<k)
    {V B : ℝ} (hV : 0≤V) (hB : 0≤B) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ {l : ℕ},3≤l+1 → ∀ n : ℕ,
      ∀ (a : ℂ) (d : F→ℂ) (Y : J[l]→U), ‖a‖≤1 → ‖d‖≤V → (Matrix.diagonal d).trace=0 →
      ∀ (I : Finset J[l]) (Ξ : J[l]→M) (hΞ : ∀ i, (Ξ i).IsHermitian),
      (∀ i,ginibreMatrixOperatorNorm (Ξ i)≤δ) →
      (∀ i∈I,
        ginibreRingAngularIncrement Y ((finRotate (l+1)).symm i)=
          ginibreHermitianExponential (Ξ ((finRotate (l+1)).symm i)) (hΞ _) ∧
        ginibreRingAngularIncrement Y i=ginibreHermitianExponential (Ξ i) (hΞ i)) →
      ∀ ε : ℝ,0≤ε → ((k+n:ℕ):ℝ)*ε≤B → ((k+n:ℕ):ℝ)*(l+1:ℝ)*ε^2≤1 →
      (∏ i∈I,crossoverBulkCenteredRadialAngularSiteWeight n (fun v ↦ a+(ε:ℂ)*d v) a Y i) ≤
        (∏ i∈I,crossoverBulkOrdinaryAngularSiteWeight (‖a‖^2) n (ginibreRingRadialAngularFactor Y i)) *
          Real.exp (C*(1+((Finset.univ \ I).card:ℝ)+∑ i,(ginibreMatrixOperatorNorm (Ξ i))^2)) := by
  classical
  obtain ⟨δ₁,C₁,hδ₁,hC₁,HS⟩ :=
    exists_crossoverBulkMicroscopicRadialSource_intactRuns_le hk zero_le_one hV
  obtain ⟨δ₂,C₂,hδ₂,hC₂,HT⟩ := exists_abs_trace_re_bulkAngularInverse_sub_one_le hk
  let C := 1+C₁*(1+B)+2*(k:ℝ)*C₂
  refine ⟨min δ₁ δ₂,C,lt_min hδ₁ hδ₂,by unfold C; positivity,?_⟩
  intro l hL n a d Y ha hd hD I Ξ hΞ hSmall hStep ε hε hScale₁ hScale₂
  let Γ (i : J[l]) := ginibreRingRadialAngularFactor Y i
  let q := ‖a‖^2
  let p := (finRotate (l+1)).symm
  let u (i : J[l]) := ginibreMatrixOperatorNorm (Ξ i)
  let r (i : J[l]) := max (u (p i)) (u i)
  let S (i : J[l]) := (ginibreRingRadialShift (fun v ↦ a+(ε:ℂ)*d v) Y i).trace -
    (ginibreRingRadialShift (fun _ ↦ a) Y i).trace
  let w : ℝ := ((k+n:ℕ):ℝ)
  let m : ℝ := ((Finset.univ \ I).card:ℝ)
  let E := ∑ i,u i^2
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm : 0≤m := Nat.cast_nonneg _
  have hw : 0≤w := Nat.cast_nonneg _
  have hq : 0≤q ∧ q≤1 := ⟨sq_nonneg _,by
    unfold q; nlinarith only [ha,norm_nonneg a,mul_nonneg (norm_nonneg a) (sub_nonneg.mpr ha)]⟩
  have hΓ (i : J[l]) (hi : i∈I) : IsUnit (Γ i).det ∧ |((Γ i)⁻¹-1).trace.re|≤C₂*(r i)^2 := by
    rw [show Γ i = _ from ginibreRingRadialAngularFactor_eq_exponential_of_pair hL Y i
      (Ξ (p i)) (Ξ i) (hΞ _) (hΞ i) (hStep i hi).1 (hStep i hi).2]
    exact HT _ _ (hΞ _) (hΞ _) (max_le ((hSmall _).trans (min_le_right _ _))
      ((hSmall _).trans (min_le_right _ _)))
  have hS := HS hL a d Y ha hd hD I Ξ hΞ (fun i ↦ (hSmall i).trans (min_le_left _ _)) hStep ε hε
  change ‖∑ i∈I,S i‖≤C₁*(ε*m+ε*E+(l+1:ℝ)*ε^2) at hS
  have hSBound : w*(∑ i∈I,(S i).re)≤C₁*(B*m+B*E+1) := by
    have h : (∑ i∈I,(S i).re)≤‖∑ i∈I,S i‖ := by rw [← Complex.re_sum]; exact Complex.re_le_norm _
    refine (mul_le_mul_of_nonneg_left (h.trans hS) hw).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hScale₁ hm
    have h₂ := mul_le_mul_of_nonneg_right hScale₁ hE
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) hScale₂) hC₁.le
    nlinarith only [h₃]
  have hRSum : ∑ i∈I,(r i)^2≤2*E := by
    calc
      _ ≤ ∑ i∈I,(u (p i)^2+u i^2) := by
        apply Finset.sum_le_sum
        intro i _
        rcases le_total (u (p i)) (u i) with h | h
        · change (max (u (p i)) (u i))^2≤_
          rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
        · change (max (u (p i)) (u i))^2≤_
          rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ ∑ i,(u (p i)^2+u i^2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ ↦ by positivity)
      _ = _ := by rw [Finset.sum_add_distrib,Equiv.sum_comp p (fun i ↦ u i^2),two_mul]
  have hTr : ∑ i∈I,(k:ℝ)*q*((Γ i)⁻¹-1).trace.re≤2*(k:ℝ)*C₂*E := by
    calc
      _ ≤ ∑ i∈I,(k:ℝ)*C₂*(r i)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (le_abs_self _).trans (hΓ i hi).2
        have h' := mul_le_mul_of_nonneg_left h (show 0≤(k:ℝ)*q by positivity)
        refine h'.trans ?_
        have hq' := mul_le_mul_of_nonneg_right hq.2 (show 0≤(k:ℝ)*C₂*(r i)^2 by positivity)
        nlinarith only [hq']
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hRSum (by positivity)).trans_eq (by ring)
  have hCenter (i : J[l]) (hi : i∈I) :
      w*((ginibreRingRadialShift (fun v ↦ a+(ε:ℂ)*d v) Y i).trace.re-(k:ℝ)*q) =
        (n:ℝ)*q*((Γ i)⁻¹-1).trace.re+
          (k:ℝ)*q*((Γ i)⁻¹-1).trace.re+w*(S i).re := by
    have hScalar : (ginibreRingRadialShift (fun _ ↦ a) Y i).trace = (‖a‖^2:ℝ) • (Γ i)⁻¹.trace := by
      simpa only [Γ,Complex.ofReal_zero,zero_mul,add_zero,zero_pow (by decide : (2:ℕ)≠0)] using
        trace_ginibreRingRadialShift_microscopic a 0 d Y i (hΓ i hi).1
    rw [show (S i).re=_ from Complex.sub_re _ _,hScalar,Matrix.trace_sub,Complex.sub_re,
      Matrix.trace_one,Fintype.card_fin,Complex.natCast_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold w q
    push_cast
    ring
  unfold crossoverBulkCenteredRadialAngularSiteWeight crossoverBulkOrdinaryAngularSiteWeight
  simp_rw [Finset.prod_mul_distrib,← Real.exp_sum]
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_congr rfl hCenter,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show (∑ i∈I,w*(S i).re)=w*(∑ i∈I,(S i).re) from (Finset.mul_sum ..).symm]
  change _ ≤ (n:ℝ)*q*(∑ i∈I,((Γ i)⁻¹-1).trace.re)+C*(1+m+E)
  unfold C
  nlinarith only [hSBound,hTr,show 0≤(1+C₁*B+2*(k:ℝ)*C₂)+(1+C₁+2*(k:ℝ)*C₂)*m+(1+C₁)*E by positivity]

end NHBandPoisson
