module

public import NHBandPoisson.GinibreCyclicAngularAction
public import NHBandPoisson.GinibreMatrixHeatEnergy
public import NHBandPoisson.GinibreComplexAngularMultiplier

/-! The transported angular density differs from the product heat density
by the exact linear Jacobian, the Gaussian prefactor and a complex tilt. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "G" => ComplexUnitary (Fin k)

def ginibreAngularHeatLogRatio (k : ℕ) (τ : ℝ) (X : Matrix (Fin k) (Fin k) ℂ)
    (u : ComplexUnitary (Fin k)) : ℝ :=
  Real.log (ginibreUnitaryHeatReal k τ u /
    (ginibreHeatGaussianPrefactor k τ*Real.exp (-ginibreHilbertSchmidtSq X/(2*τ))))

def ginibreAngularHeatRealError {I : Type*} [Fintype I] (τ d J : ℝ) (S : ℂ)
    (z : I → M) (u : I → G) : ℝ :=
  S.re+(∑ i, ginibreHilbertSchmidtSq (z i))/(2*τ)-Real.log (J/d)-
    ∑ i, ginibreAngularHeatLogRatio k τ (z i) (u i)

set_option maxHeartbeats 1800000 in
theorem exp_div_ginibreAngularHeatJacobian_eq {I : Type*} [Fintype I]
    {τ d J : ℝ} (hτ : 0<τ) (hd : 0<d) (hJ : 0<J) (S : ℂ) (z : I → M) (u : I → G)
    (hHeat : ∀ i, 0<ginibreUnitaryHeatReal k τ (u i)) :
    Complex.exp S/(J:ℂ) =
      ((∏ i, ginibreUnitaryHeatReal k τ (u i))/
        (d*(ginibreHeatGaussianPrefactor k τ)^(Fintype.card I)):ℝ)*
      ginibreComplexAngularMultiplier (ginibreAngularHeatRealError τ d J S z u) S.im := by
  let A := ginibreHeatGaussianPrefactor k τ
  let V (i : I) := ginibreHilbertSchmidtSq (z i)
  let B (i : I) := ginibreAngularHeatLogRatio k τ (z i) (u i)
  let θ := S.im
  let R := ginibreAngularHeatRealError τ d J S z u
  have hA : 0<A := ginibreHeatGaussianPrefactor_pos k τ hτ
  have hProd : (∏ i, ginibreUnitaryHeatReal k τ (u i)) =
      A^(Fintype.card I)*Real.exp (-(∑ i, V i)/(2*τ)+∑ i, B i) := by
    have he (i : I) : ginibreUnitaryHeatReal k τ (u i)=
        A*Real.exp (-V i/(2*τ))*Real.exp (B i) := by
      unfold B ginibreAngularHeatLogRatio V
      rw [Real.exp_log (div_pos (hHeat i) (mul_pos hA (Real.exp_pos _))),
        mul_div_cancel₀ _ (ne_of_gt (mul_pos hA (Real.exp_pos _)))]
    simp_rw [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum]
    rw [mul_assoc,← Real.exp_add]
    congr 2
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
  have hJd : Real.exp (Real.log (J/d))=J/d := Real.exp_log (div_pos hJ hd)
  have hS : S=(S.re:ℂ)+Complex.I*(θ:ℂ) := by
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im S).symm
  have hE : Complex.exp S=(Real.exp S.re:ℂ)*Complex.exp (Complex.I*(θ:ℂ)) := by
    conv_lhs => rw [hS,Complex.exp_add,← Complex.ofReal_exp]
  have hDen : (∏ i, ginibreUnitaryHeatReal k τ (u i)) / (d*A^(Fintype.card I)) =
      Real.exp (-(∑ i, V i)/(2*τ)+∑ i, B i)/d := by
    rw [hProd]
    have hA' : A^(Fintype.card I)≠0 := pow_ne_zero _ hA.ne'
    field_simp
  have hReal : Real.exp S.re/J=
      (Real.exp (-(∑ i, V i)/(2*τ)+∑ i, B i)/d)*Real.exp R := by
    rw [div_mul_eq_mul_div,← Real.exp_add]
    have he : -(∑ i, V i)/(2*τ)+(∑ i, B i)+R=S.re-Real.log (J/d) := by
      unfold R ginibreAngularHeatRealError V B
      ring
    rw [he,Real.exp_sub,hJd]
    field_simp
  change _=((∏ i, ginibreUnitaryHeatReal k τ (u i))/(d*A^(Fintype.card I)):ℝ)*
    ginibreComplexAngularMultiplier R θ
  rw [hDen,hE,ginibreComplexAngularMultiplier,Complex.exp_add,← Complex.ofReal_exp]
  calc
    _ = ((Real.exp S.re/J:ℝ):ℂ)*Complex.exp (Complex.I*(θ:ℂ)) := by
      rw [Complex.ofReal_div,div_mul_eq_mul_div]
    _ = _ := by rw [hReal,Complex.ofReal_mul,mul_assoc]

private theorem ginibre_sum_abs_logJacobian_le {I : Type*} [Fintype I]
    (p : I ≃ I) {b D C d J : ℝ} (hb : 0≤b) (hb₁ : b<1) (hD : 0≤D) (hC : 0≤C)
    (hd : 0<d) (x z : I → M)
    (hMem : ∀ i, ‖x i‖ ≤ D*ginibreGeometricMemory p b (fun j ↦ ‖z j‖) i)
    (hJac : ∃ e : ℝ, |e|≤C*∑ i, ginibreHilbertSchmidtSq (x i) ∧ J=d*Real.exp e) :
    0<J ∧ |Real.log (J/d)|≤(C*(k:ℝ)^2*(D/(1-b))^2)*(∑ i, ‖z i‖^2) := by
  obtain ⟨e,he,rfl⟩ := hJac
  refine ⟨mul_pos hd (Real.exp_pos _),?_⟩
  rw [mul_comm d, mul_div_cancel_right₀ _ hd.ne',Real.log_exp]
  have hS := (sum_pow_ginibreGeometricMemory_bounds p hb hb₁ hD (fun i ↦ ‖x i‖)
    (fun j ↦ ‖z j‖) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hMem).1
  calc
    _ ≤ C*∑ i, ginibreHilbertSchmidtSq (x i) := he
    _ ≤ C*∑ i, (k:ℝ)^2*‖x i‖^2 := by
      gcongr with i _
      exact ginibreHilbertSchmidtSq_le_operator (x i)
    _ = (C*(k:ℝ)^2)*(∑ i, ‖x i‖^2) := by rw [← Finset.mul_sum,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 3200000 in
theorem exists_ginibreAngularHeatRealError_le (k : ℕ) :
    ∃ t₀ s : ℝ, 0<t₀ ∧ 0<s ∧ ∀ b D B C : ℝ, 0≤b → b<1 → 0≤D → 0≤B → 0≤C →
      ∃ K : ℝ, 0<K ∧ ∀ {I : Type} [Fintype I] (p : I ≃ I)
        (τ W d J : ℝ), 0<τ → τ≤t₀ → 0≤W → 0<d →
        ∀ (x z : I → Matrix (Fin k) (Fin k) ℂ) (u : I → ComplexUnitary (Fin k)) (S : ℂ),
        (∀ i, (z i).IsHermitian ∧ ginibreHilbertSchmidtSq (z i)<s ∧
          (u i).val=ginibreMatrixExponential (Complex.I • z i)) →
        (∀ i, ‖x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖z j‖) i) →
        (∃ e : ℝ, |e|≤C*∑ i, ginibreHilbertSchmidtSq (x i) ∧ J=d*Real.exp e) →
        |S.re+(∑ i, ginibreHilbertSchmidtSq (z i))/(2*τ)|≤B*(W*(∑ i, ‖z i‖^4)+∑ i, ‖z i‖^2) →
        0<J ∧ (∀ i, 0<ginibreUnitaryHeatReal k τ (u i)) ∧
        |ginibreAngularHeatRealError τ d J S z u|≤
          K*((Fintype.card I:ℝ)*τ+W*(∑ i, (ginibreAngularStepEnergy (u i))^2)+
            ∑ i, ginibreAngularStepEnergy (u i)) := by
  obtain ⟨t₀,s₀,A,ht₀,hs₀,hA,hHeat⟩ := exists_ginibreHeatMatrixLog_relative k
  let s := min s₀ (Real.pi^2)
  let m := (k:ℝ)*(Real.pi/2)
  let a := (Real.pi/2)^2
  refine ⟨t₀,s,ht₀,lt_min hs₀ (by positivity),?_⟩
  intro b D B C hb hb₁ hD hB hC
  let H := C*(k:ℝ)^2*(D/(1-b))^2
  let K := A+B*m^4+(B+H)*m^2+A*a
  have hH : 0≤H := by unfold H; positivity
  refine ⟨K,by unfold K; positivity,?_⟩
  intro I _ p τ W d J hτ hTime hW hd x z u S hZ hMem hJac hAction
  obtain ⟨hJ,hJlog⟩ := ginibre_sum_abs_logJacobian_le p hb hb₁ hD hC hd x z hMem hJac
  have hHS (i : I) : ginibreHilbertSchmidtSq (z i)≤Real.pi^2 :=
    ((hZ i).2.1.trans_le (min_le_right _ _)).le
  have hR (i : I) := hHeat τ hτ hTime (z i) (hZ i).1
    ((hZ i).2.1.trans_le (min_le_left _ _)) (u i) (hZ i).2.2
  have hPos (i : I) : 0<ginibreUnitaryHeatReal k τ (u i) := by
    have hQ := mul_pos (ginibreHeatGaussianPrefactor_pos k τ hτ)
      (Real.exp_pos (-ginibreHilbertSchmidtSq (z i)/(2*τ)))
    exact (div_pos_iff_of_pos_right hQ).mp (hR i).1
  refine ⟨hJ,hPos,?_⟩
  let E (i : I) := ginibreAngularStepEnergy (u i)
  let E₁ := ∑ i, E i
  let E₂ := ∑ i, (E i)^2
  let L : ℝ := Fintype.card I
  have hE (i : I) : 0≤E i := ginibreAngularStepEnergy_nonneg _
  have hM : 0≤m := by unfold m; positivity
  have hNorm (i : I) : ‖z i‖≤m*Real.sqrt (E i) :=
    norm_ginibreHermitian_le_sqrt_angularStepEnergy _ (hZ i).1 _ (hZ i).2.2 (hHS i)
  have h₂ : (∑ i, ‖z i‖^2)≤m^2*E₁ := by
    dsimp only [E₁]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2
    rwa [mul_pow,Real.sq_sqrt (hE i)] at h
  have h₄ : (∑ i, ‖z i‖^4)≤m^4*E₂ := by
    dsimp only [E₂]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 4
    rwa [mul_pow,show (Real.sqrt (E i))^4=((Real.sqrt (E i))^2)^2 by ring,
      Real.sq_sqrt (hE i)] at h
  have hHeatLog : |∑ i, ginibreAngularHeatLogRatio k τ (z i) (u i)|≤
      A*(L*τ+a*E₁) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h' (i : I) : ginibreHilbertSchmidtSq (z i)≤a*E i :=
      ginibreHilbertSchmidtSq_le_angularStepEnergy _ (hZ i).1 _ (hZ i).2.2 (hHS i)
    calc
      _ ≤ ∑ i, A*(τ+a*E i) := Finset.sum_le_sum fun i _ ↦
        ((hR i).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right (h' i) _) hA.le))
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ← Finset.mul_sum]
  unfold ginibreAngularHeatRealError
  calc
    _ ≤ (|S.re+(∑ i, ginibreHilbertSchmidtSq (z i))/(2*τ)|+
      |Real.log (J/d)|)+|∑ i, ginibreAngularHeatLogRatio k τ (z i) (u i)| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ (B*(W*(m^4*E₂)+m^2*E₁)+H*(m^2*E₁))+A*(L*τ+a*E₁) := by
      exact add_le_add (add_le_add (hAction.trans (by gcongr))
        (hJlog.trans (mul_le_mul_of_nonneg_left h₂ hH))) hHeatLog
    _ ≤ _ := by
      change _≤K*(L*τ+W*E₂+E₁)
      have hQ₁ : 0≤E₁ := Finset.sum_nonneg (fun i _ ↦ hE i)
      have hQ₂ : 0≤E₂ := Finset.sum_nonneg (fun i _ ↦ pow_nonneg (hE i) 2)
      have hL : 0≤L := by unfold L; positivity
      have hn₁ : 0≤B*m^4 := mul_nonneg hB (pow_nonneg hM 4)
      have hn₂ : 0≤(B+H)*m^2 := mul_nonneg (add_nonneg hB hH) (sq_nonneg m)
      have hn₃ : 0≤A*a := by unfold a; positivity
      have h₁ : A≤K := by unfold K; linarith only [hn₁,hn₂,hn₃]
      have h₂ : B*m^4≤K := by unfold K; linarith only [hA,hn₂,hn₃]
      have h₃ : (B+H)*m^2+A*a≤K := by unfold K; linarith only [hA,hn₁]
      calc
        _ = A*(L*τ)+(B*m^4)*(W*E₂)+((B+H)*m^2+A*a)*E₁ := by ring
        _ ≤ K*(L*τ)+K*(W*E₂)+K*E₁ := by gcongr
        _ = _ := by ring

end NHBandPoisson
