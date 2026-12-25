module

public import NHBandPoisson.CrossoverBulkRadialShiftSector

/-! The ordinary prefactor in the mixed radial formula has the bulk
angular action at the microscopic center. Its source correction pays
only for the damaged pairs and the total angular energy. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 8500000 in
theorem exists_crossoverBulkAngularSectorPrefactor_le (k : ℕ) {V B : ℝ} (hV : 0≤V) (hB : 0≤B) :
    ∃ q₀ C : ℝ, 0<q₀ ∧ 0<C ∧ ∀ {l : ℕ}, 3≤l+1 → ∀ n : ℕ,
      ∀ (s : ℂ) (d : F[k]→ℂ) (Y : J[l]→U[k]) (D : Finset J[l]),
      ‖s‖≤1 → ‖d‖≤V → (Matrix.diagonal d).trace=0 →
      (∀ i∉D,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q₀) →
      ∀ (ε e c : ℝ), 0≤ε → 0≤e → e≤1 → e≤‖s‖+V*ε →
      (((k+1)+n:ℕ):ℝ)*ε≤B → (((k+1)+n:ℕ):ℝ)*(l+1:ℝ)*ε^2≤1 →
      let a := crossoverCompactDamagedPairSet D
      let g := Finset.univ \ a
      let w : ℝ := (k+1+n:ℕ)
      let z (j : F[k]) := s+(ε:ℂ)*d j
      let G := ∑ i,ginibreRingAngularGap Y i
      (∏ i∈g,crossoverBulkCenteredRadialAngularSiteWeight n z s Y i) *
        Real.exp (w*(k+1:ℝ)*(e^2-‖s‖^2)*(a.card:ℝ)-c*(n:ℝ)*∑ i∈a,ginibreRingAngularGap Y i) ≤
      crossoverBulkOrdinaryIntactAngularWeight a n (‖s‖^2) c Y *
        Real.exp (C*(1+(D.card:ℝ))+C*G) := by
  obtain ⟨r,C₀,hr,hC₀,HWeight⟩ := exists_crossoverBulkCenteredRadialAngularSiteWeight_intact_le
    (Nat.succ_pos k) hV hB
  obtain ⟨q₀,hq₀,readout,_,HLog⟩ := exists_crossoverBulk_smallStep_log k hr
  let T := ((k+1:ℝ)*(Real.pi/2))^2
  let L := 2*(k+1:ℝ)*V*B
  let C := 1+2*C₀+C₀*T+2*L
  have hT : 0≤T := sq_nonneg _
  have hL : 0≤L := by unfold L; positivity
  refine ⟨q₀,C,hq₀,by unfold C; positivity,?_⟩
  intro l hN n s d Y D hs hd hTrace hstep ε e c hε he he₁ hOff hScale hScale₂ a g w z G
  classical
  let u := ginibreRingAngularIncrement Y
  let y (i : J[l]) := crossoverCompactFrobeniusCoordinates (k+1) (readout (u i))
  let ξ (i : J[l]) := if i∈D then (0:M[k]) else y i
  have hLog (i : J[l]) (hi : i∉D) := HLog (u i) (hstep i hi)
  have hξ (i : J[l]) : (ξ i).IsHermitian := by
    unfold ξ
    split_ifs
    · exact Matrix.isHermitian_zero
    · exact isHermitian_crossoverCompactFrobeniusCoordinates _
  have hZero : ginibreMatrixOperatorNorm (0:M[k])=0 := by
    rw [ginibreMatrixOperatorNorm_eq]
    simp
  have hh (i : J[l]) : ginibreMatrixOperatorNorm (ξ i)≤r := by
    by_cases hi : i∈D
    · rw [show ξ i=0 from ite_eq_left hi,hZero]
      exact hr.le
    · rw [show ξ i=y i from ite_eq_right hi]
      exact (hLog i hi).2.2
  have hEq (i : J[l]) (hi : i∉D) : u i=ginibreHermitianExponential (ξ i) (hξ i) := by
    apply Subtype.ext
    change (u i).val=ginibreMatrixExponential (Complex.I • ξ i)
    rw [show ξ i=y i from ite_eq_right hi]
    exact (hLog i hi).1
  have hReg (i : J[l]) (hi : i∈g) :
      (finRotate (l+1)).symm i∉D ∧ i∉D := by
    have h := (Finset.mem_sdiff.mp hi).2
    rw [show i∈a ↔ _ from mem_crossoverCompactDamagedPairSet D i] at h
    exact not_or.mp h
  have hW := HWeight hN n s d Y hs hd hTrace g ξ hξ hh
    (fun i hi ↦ ⟨hEq _ (hReg i hi).1,hEq _ (hReg i hi).2⟩) ε hε hScale hScale₂
  have hAg : Finset.univ \ g=a := by ext i; simp [g]
  rw [hAg] at hW
  have hStepSq (i : J[l]) : ginibreMatrixOperatorNorm (ξ i)^2≤T*ginibreAngularStepEnergy (u i) := by
    by_cases hi : i∈D
    · rw [show ξ i=0 from ite_eq_left hi,hZero,zero_pow (by decide : (2:ℕ)≠0)]
      exact mul_nonneg hT (ginibreAngularStepEnergy_nonneg _)
    · rw [show ξ i=y i from ite_eq_right hi]
      have hnn : 0≤ginibreMatrixOperatorNorm (y i) := by
        rw [ginibreMatrixOperatorNorm_eq]; exact NNReal.coe_nonneg _
      have h₁ := pow_le_pow_left₀ hnn (ginibreMatrixOperatorNorm_le_hilbertSchmidt (y i)) 2
      rw [mul_pow,Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' _)] at h₁
      refine h₁.trans ?_
      have h₂ := ginibreHilbertSchmidtSq_le_angularStepEnergy (y i)
        (isHermitian_crossoverCompactFrobeniusCoordinates _) (u i) (hLog i hi).1 (hLog i hi).2.1
      have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg ((k+1:ℕ):ℝ))
      simpa only [T,Nat.cast_add,Nat.cast_one,mul_pow,mul_assoc] using h₃
  have hG : 0≤G := Finset.sum_nonneg fun i _ ↦ (ginibreRingAngularGap_range Y i).1
  have hSq : ∑ i,ginibreMatrixOperatorNorm (ξ i)^2≤T*G := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ hStepSq i
    rw [← Finset.mul_sum] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hT)
    rw [show G=2*∑ i,ginibreAngularStepEnergy (u i) from sum_ginibreRingAngularGap Y]
    linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun i _ ↦ ginibreAngularStepEnergy_nonneg (u i))]
  have hCard : (a.card:ℝ)≤2*D.card := by
    exact_mod_cast card_crossoverCompactDamagedPairSet_le D
  have hDiff : e^2-‖s‖^2≤2*V*ε := by
    have h₁ := mul_le_mul_of_nonneg_right (show e-‖s‖≤V*ε by linarith only [hOff])
      (add_nonneg he (norm_nonneg s))
    have h₂ := mul_le_mul_of_nonneg_left (show e+‖s‖≤2 by linarith only [hs,he₁])
      (mul_nonneg hV hε)
    nlinarith only [h₁,h₂]
  have hBad : w*(k+1:ℝ)*(e^2-‖s‖^2)≤L := by
    have h := mul_le_mul_of_nonneg_left hDiff (show 0≤w*(k+1:ℝ) by unfold w; positivity)
    have h' := mul_le_mul_of_nonneg_left hScale (show 0≤2*(k+1:ℝ)*V by positivity)
    unfold L
    change w*ε≤B at hScale
    change 2*(k+1:ℝ)*V*(w*ε)≤2*(k+1:ℝ)*V*B at h'
    nlinarith only [h,h']
  refine (mul_le_mul_of_nonneg_right hW (Real.exp_nonneg _)).trans ?_
  unfold crossoverBulkOrdinaryIntactAngularWeight
  change (_*Real.exp _)*Real.exp _ ≤ (_*Real.exp _)*Real.exp _
  simp only [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ ↦ by unfold crossoverBulkOrdinaryAngularSiteWeight; positivity)
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hBad (Nat.cast_nonneg (α:=ℝ) a.card)
  have h₂ := mul_le_mul_of_nonneg_left hCard (show 0≤C₀+L by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hSq hC₀.le
  have hC₁ : C₀≤C := by unfold C; nlinarith only [hC₀,hL,mul_nonneg hC₀.le hT]
  have hC₂ : 2*(C₀+L)≤C := by unfold C; nlinarith only [mul_nonneg hC₀.le hT]
  have hC₃ : C₀*T≤C := by unfold C; linarith only [hC₀,hL]
  have h₄ := mul_le_mul_of_nonneg_right hC₂ (Nat.cast_nonneg (α:=ℝ) D.card)
  have h₅ := mul_le_mul_of_nonneg_right hC₃ hG
  linarith only [h₁,h₂,h₃,hC₁,h₄,h₅]

end NHBandPoisson
