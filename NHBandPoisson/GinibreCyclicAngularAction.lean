module

public import NHBandPoisson.GinibreSummedAngularLogdet
public import NHBandPoisson.GinibreCyclicAngularErrors
public import NHBandPoisson.GinibreAngularCubicReplacement

/-! In the nonlinear inverse chart the ordinary angular action is
the heat quadratic plus the linearized imaginary cubic. The error is
bounded by the transported quartic and quadratic sums. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreCyclicOrdinaryAngularAction {J : Type*} [Fintype J]
    (p : J ≃ J) (W q : ℝ) (ξ : J → M) : ℂ :=
  (W:ℂ)*(∑ i, ginibreOrdinaryAngularLog q (ξ (p i)) (ξ i))-
    (k:ℂ)*(∑ i, ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i))

theorem sum_im_ginibreAngularLogCubic_eq_mixed_re {J : Type*} [Fintype J]
    (p : J ≃ J) (q : ℝ) (X : J → M) :
    (∑ i, (ginibreAngularLogCubic q (X (p i)) (X i)).im)=
      (1/54:ℝ)*(∑ i, (ginibreAngularMixedCubic (X (p i)) (X i)).re) := by
  have h := congrArg Complex.im (sum_ginibreAngularLogCubic_eq_mixed p q X)
  rw [show Complex.I/54=Complex.I*((1/54:ℝ):ℂ) by norm_num [Complex.ofReal_div]; ring,
    mul_assoc,Complex.I_mul_im,Complex.re_ofReal_mul,Complex.im_sum,Complex.re_sum] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem exists_norm_ginibreCyclicOrdinaryAngularAction_error_le (k₀ : ℕ) (hk : 0<k₀)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (b D : ℝ), 0≤b → b<1 → 0<D → ∃ C : ℝ, 0<C ∧ ∀ {J : Type} [Fintype J] (p : J ≃ J) (q W : ℝ),
      q∈Icc (0:ℝ) qMax → 0≤W →
      ∀ ξ ζ Y : J → Matrix (Fin k₀) (Fin k₀) ℂ,
      (∀ i, (ξ i).IsHermitian ∧ ‖ξ i‖≤δ) → (∀ i, ‖ζ i‖≤1) →
      (∀ i, ‖ξ i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ j‖) i) →
      (∀ i, ‖ξ i-Y i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ j‖^2) i) →
      ginibreCyclicIncrementTransfer p (ginibreAngularIncrementWeight q)
        (1-ginibreAngularIncrementWeight q) ξ=ζ →
      let Q : ℝ := -(W*(1-q)/3)*(∑ i, ginibreHilbertSchmidtSq (ζ i))
      let Φ : ℝ := W*(∑ i, (ginibreAngularLogCubic q (Y (p i)) (Y i)).im)
      ‖ginibreCyclicOrdinaryAngularAction p W q ξ-((Q:ℂ)+Complex.I*(Φ:ℂ))‖≤
        C*(W*(∑ i, ‖ζ i‖^4)+∑ i, ‖ζ i‖^2) := by
  obtain ⟨r,A,hr,_,hA,hLog⟩ := exists_norm_ginibreSummedOrdinaryAngularLog_remainder k₀ hk
  obtain ⟨s,B,hs,hB,hLog0⟩ := exists_norm_ginibreSummedOrdinaryAngularLog_zero k₀ hk
  obtain ⟨Q₀,u,hQ₀,hu,hQuadratic⟩ :=
    exists_abs_sum_ginibreCyclicIncrementTransfer_sq_sub_linear_le (k:=k₀) hk hq₀ hq₁
  let δ := min r (min s u)
  refine ⟨δ,lt_min hr (lt_min hs hu),fun b D hb hb₁ hD ↦ ?_⟩
  let a := D/(1-b)
  let E := 6*(k₀:ℝ)*(2*(2*a)^4+a^2)/54
  let C := (A+Q₀)*a^4+E+(k₀:ℝ)*B*a^2
  have ha : 0<a := div_pos hD (sub_pos.mpr hb₁)
  have hE : 0≤E := by unfold E; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro J _ p q W hq hW ξ ζ Y hξ hζ hMem hDiff hTr Q Φ
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let c := (1-q)/3
  let S := ∑ i, ginibreOrdinaryAngularLog q (ξ (p i)) (ξ i)
  let S₀ := ∑ i, ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i)
  let Q₁ := -c*(∑ i, ginibreHilbertSchmidtSq (β₀ • ξ (p i)+β₁ • ξ i))
  let Q₂ := -c*(∑ i, ginibreHilbertSchmidtSq (ζ i))
  let P (x : J → Matrix (Fin k₀) (Fin k₀) ℂ) :=
    ∑ i, (ginibreAngularLogCubic q (x (p i)) (x i)).im
  let Z₄ := ∑ i, ‖ζ i‖^4
  let Z₂ := ∑ i, ‖ζ i‖^2
  have hq' := hq.2.trans_lt hq₁
  have hc : 0≤c := by unfold c; linarith
  have hc₁ : c≤1 := by unfold c; linarith [hq.1]
  have hL : ‖S-((Q₁:ℂ)+Complex.I*(P ξ:ℂ))‖≤A*∑ i, ‖ξ i‖^4 :=
    hLog p ξ (fun i ↦ ⟨(hξ i).1,(hξ i).2.trans (min_le_left r (min s u))⟩) q hq.1 hq'
  have h0 : ‖S₀‖≤B*∑ i, ‖ξ i‖^2 :=
    hLog0 p ξ (fun i ↦ ⟨(hξ i).1,(hξ i).2.trans ((min_le_right r (min s u)).trans (min_le_left s u))⟩)
  have hQ : |Q₁-Q₂|≤Q₀*∑ i, ‖ξ i‖^4 := by
    have h := hQuadratic p q hq ξ (fun i ↦ (hξ i).1)
      (fun i ↦ (hξ i).2.trans ((min_le_right r (min s u)).trans (min_le_right s u)))
    dsimp only at h
    rw [hTr] at h
    have hEq : Q₁-Q₂ =
        c*((∑ i, ginibreHilbertSchmidtSq (ζ i))-
          (∑ i, ginibreHilbertSchmidtSq (ginibreCyclicLinearFilter p β₀ β₁ ξ i))) := by
      unfold Q₁ Q₂ ginibreCyclicLinearFilter
      ring
    rw [hEq,abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left h hc).trans (mul_le_of_le_one_left (by positivity) hc₁)
  have hd (i : J) : ginibreGeometricMemory p b (fun j ↦ ‖ζ j‖^2) i≤
      ginibreGeometricMemory p b (fun j ↦ ‖ζ j‖) i := by
    have h := summable_ginibreGeometricMemory p hb hb₁ (fun j ↦ ‖ζ j‖^2) (fun _ ↦ sq_nonneg _) i
    exact h.tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left
        (by dsimp only; rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) (hζ _))
        (pow_nonneg hb _))
      (summable_ginibreGeometricMemory p hb hb₁ (fun j ↦ ‖ζ j‖) (fun _ ↦ norm_nonneg _) i)
  have hξ' (i : J) : ‖ξ i‖≤(2*D)*ginibreGeometricMemory p b (fun j ↦ ‖ζ j‖) i :=
    (hMem i).trans (mul_le_mul_of_nonneg_right (by linarith) (ginibreGeometricMemory_nonneg p hb
      (fun j ↦ ‖ζ j‖) (fun _ ↦ norm_nonneg _) i))
  have hY (i : J) : ‖Y i‖≤(2*D)*ginibreGeometricMemory p b (fun j ↦ ‖ζ j‖) i := by
    refine (norm_le_norm_sub_add (Y i) (ξ i)).trans ?_
    rw [norm_sub_rev]
    exact (add_le_add ((hDiff i).trans (mul_le_mul_of_nonneg_left (hd i) hD.le))
      (hMem i)).trans_eq (by ring)
  have hP : |P ξ-P Y|≤E*Z₄ := by
    have h := abs_sum_ginibreAngularMixedCubic_replace_of_memory_le p ξ Y hb hb₁
      (by positivity : 0≤2*D) hD.le (fun j ↦ ‖ζ j‖) (fun _ ↦ norm_nonneg _) hξ' hY hDiff
    unfold P
    rw [sum_im_ginibreAngularLogCubic_eq_mixed_re,sum_im_ginibreAngularLogCubic_eq_mixed_re,
      ← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by norm_num : 0≤(1/54:ℝ))]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold E Z₄ a; ring)
  have hTriangle : ‖S-((Q₂:ℂ)+Complex.I*(P Y:ℂ))‖≤(A+Q₀)*(∑ i, ‖ξ i‖^4)+E*Z₄ := by
    have hEq : S-((Q₂:ℂ)+Complex.I*(P Y:ℂ)) =
        (S-((Q₁:ℂ)+Complex.I*(P ξ:ℂ)))+((Q₁-Q₂:ℝ):ℂ)+Complex.I*((P ξ-P Y:ℝ):ℂ) := by
      push_cast
      ring
    have hQ' : ‖((Q₁-Q₂:ℝ):ℂ)‖≤Q₀*∑ i, ‖ξ i‖^4 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hQ
    have hP' : ‖Complex.I*((P ξ-P Y:ℝ):ℂ)‖≤E*Z₄ := by
      simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using hP
    rw [hEq]
    calc
      _ ≤
          ‖(S-((Q₁:ℂ)+Complex.I*(P ξ:ℂ)))+((Q₁-Q₂:ℝ):ℂ)‖+
            ‖Complex.I*((P ξ-P Y:ℝ):ℂ)‖ := norm_add_le _ _
      _ ≤ (A*(∑ i, ‖ξ i‖^4)+Q₀*(∑ i, ‖ξ i‖^4))+E*Z₄ :=
        add_le_add ((norm_add_le _ _).trans (add_le_add hL hQ')) hP'
      _ = _ := by ring
  obtain ⟨h₂,h₄⟩ := sum_pow_ginibreGeometricMemory_bounds p hb hb₁ hD.le (fun i ↦ ‖ξ i‖)
    (fun i ↦ ‖ζ i‖) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hMem
  have hEq : ginibreCyclicOrdinaryAngularAction p W q ξ-((Q:ℂ)+Complex.I*(Φ:ℂ)) =
      (W:ℂ)*(S-((Q₂:ℂ)+Complex.I*(P Y:ℂ)))-(k₀:ℂ)*S₀ := by
    unfold ginibreCyclicOrdinaryAngularAction Q Φ S S₀ Q₂ P c
    push_cast
    ring
  rw [hEq]
  calc
    _ ≤ W*‖S-((Q₂:ℂ)+Complex.I*(P Y:ℂ))‖+(k₀:ℝ)*‖S₀‖ := by
      simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hW,Complex.norm_natCast] using
        norm_sub_le ((W:ℂ)*(S-((Q₂:ℂ)+Complex.I*(P Y:ℂ)))) ((k₀:ℂ)*S₀)
    _ ≤ W*((A+Q₀)*(a^4*Z₄)+E*Z₄)+(k₀:ℝ)*(B*(a^2*Z₂)) := by
      refine add_le_add
        (mul_le_mul_of_nonneg_left (hTriangle.trans
          (add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity)) le_rfl)) hW)
        (mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left h₂ hB.le)) (by positivity))
    _ ≤ _ := by
      change _≤C*(W*Z₄+Z₂)
      have hZ₄ : 0≤Z₄ := Finset.sum_nonneg (fun i _ ↦ pow_nonneg (norm_nonneg (ζ i)) 4)
      have hZ₂ : 0≤Z₂ := Finset.sum_nonneg (fun i _ ↦ sq_nonneg (‖ζ i‖))
      have h1 : 0≤((k₀:ℝ)*B*a^2)*(W*Z₄) := by positivity
      have h2 : 0≤((A+Q₀)*a^4+E)*Z₂ := by positivity
      unfold C
      nlinarith only [h1,h2]

end NHBandPoisson
