module

public import NHBandPoisson.GinibreMicroscopicSourceBounds
public import NHBandPoisson.CrossoverAngularPairQuarticBound

/-! The traceless microscopic radial source on intact angular runs. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "J[" l "]" => Fin (l+1)

private theorem norm_trace_mul_le (A B : M) : ‖(A*B).trace‖≤(k:ℝ)^2*‖A‖*‖B‖ := by
  refine (norm_trace_le_card_mul_entrywise_norm _).trans ?_
  exact (mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le A B)
    (Nat.cast_nonneg _)).trans_eq (by ring)

private theorem norm_bulkLinearSource_le (a : ℂ) (D : M) (u : U) :
    ‖ginibreMicroscopicLinearSource a D u‖≤‖a‖*((k:ℝ)^2+1)*‖D‖ := by
  unfold ginibreMicroscopicLinearSource
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_star,Matrix.norm_conjTranspose]
  exact (add_le_add (mul_le_mul_of_nonneg_left (norm_ginibreConjugatedSource_le D u)
    (norm_nonneg _)) le_rfl).trans_eq (by ring)

set_option maxHeartbeats 3800000 in
theorem exists_crossoverBulkMicroscopicRadialSource_pair_error (hk : 0<k)
    {A V : ℝ} (hA : 0≤A) (hV : 0≤V) :
    ∃ δ C : ℝ,0<δ ∧ δ≤1 ∧ 0<C ∧ ∀ {l : ℕ},3≤l+1 →
      ∀ (a : ℂ) (d : Fin k→ℂ) (Y : J[l]→U), ‖a‖≤A → ‖d‖≤V →
      (Matrix.diagonal d).trace=0 → ∀ (i : J[l]) (X Z : M) (hX : X.IsHermitian) (hZ : Z.IsHermitian),
      ginibreRingAngularIncrement Y ((finRotate (l+1)).symm i)=ginibreHermitianExponential X hX →
      ginibreRingAngularIncrement Y i=ginibreHermitianExponential Z hZ →
      ∀ r : ℝ,0≤r → r≤δ → ginibreMatrixOperatorNorm X≤r → ginibreMatrixOperatorNorm Z≤r →
      ∀ ε : ℝ,0≤ε →
      let B := ginibreMicroscopicLinearSource a (Matrix.diagonal d) (Y i)
      let S := (ginibreRingRadialShift (fun v ↦ a+(ε:ℂ)*d v) Y i).trace -
        (ginibreRingRadialShift (fun _ ↦ a) Y i).trace
      ‖S+(ε:ℂ)*(B*ginibreAngularDevLinear X Z).trace‖≤C*(ε*r^2+ε^2) := by
  obtain ⟨δ,K,hδ,hK,H⟩ := exists_norm_ginibreAngularInverse_sub_linear_le hk
  let b := (k:ℝ)^2*(A*((k:ℝ)^2+1)*V)*K
  let c := (k:ℝ)^5*V^2*(1+K)
  refine ⟨min δ 1,1+b+c,lt_min hδ zero_lt_one,min_le_right _ _,by
    dsimp only [b,c]; positivity,?_⟩
  intro l hL a d Y ha hd hD i X Z hX hZ hPrev hNext r hr hrδ hx hz ε hε B S
  let Γ := ginibreRingRadialAngularFactor Y i
  let U₀ := ginibreConjugatedSource (Matrix.diagonal d) (Y i)
  let D := Matrix.diagonal d
  let L := ginibreAngularDevLinear X Z
  let R := Γ⁻¹-1+L
  have hg : Γ=1+ginibreAngularExponentialDeviation X Z :=
    ginibreRingRadialAngularFactor_eq_exponential_of_pair hL Y i X Z hX hZ hPrev hNext
  have hInv : IsUnit Γ.det ∧ ‖R‖≤K*r^2 ∧ ‖Γ⁻¹-1‖≤K*r := by
    simpa only [R,L,hg] using H X Z r hr (hrδ.trans (min_le_left _ _)) hx hz
  have hNormD : ‖D‖≤V := by simpa only [D,Matrix.norm_diagonal] using hd
  have hBBound : ‖B‖≤A*((k:ℝ)^2+1)*V := by
    refine (norm_bulkLinearSource_le a D (Y i)).trans ?_
    gcongr
  have hLinear : ‖(B*R).trace‖≤b*r^2 := by
    refine (norm_trace_mul_le B R).trans ?_
    calc
      _ ≤ (k:ℝ)^2*(A*((k:ℝ)^2+1)*V)*(K*r^2) := by gcongr; exact hInv.2.1
      _ = _ := by unfold b; ring
  have hOne : ‖(1:M)‖≤1 := Matrix.norm_le_iff zero_le_one |>.mpr fun i j ↦ by
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have hInvNorm : ‖Γ⁻¹‖≤1+K := by
    rw [show Γ⁻¹=(Γ⁻¹-1)+1 by abel]
    refine (norm_add_le _ _).trans ((add_le_add (hInv.2.2.trans ?_) hOne).trans_eq (add_comm _ _))
    exact (mul_le_mul_of_nonneg_left (hrδ.trans (min_le_right _ _)) hK.le).trans_eq (mul_one _)
  have hU₀ : ‖U₀‖≤(k:ℝ)^2*V := (norm_ginibreConjugatedSource_le D (Y i)).trans
    (mul_le_mul_of_nonneg_left hNormD (by positivity))
  have hQuadratic : ‖(U₀*Γ⁻¹*Dᴴ).trace‖≤c := by
    have hD' : ‖Dᴴ‖≤V := by rwa [Matrix.norm_conjTranspose]
    refine (norm_trace_mul_le (U₀*Γ⁻¹) Dᴴ).trans ?_
    calc
      _ ≤ (k:ℝ)^2*((k:ℝ)*((k:ℝ)^2*V)*(1+K))*V := by
        have h := norm_mul_matrix_entrywise_le U₀ Γ⁻¹
        gcongr ?_ * ?_ * ?_
        exact h.trans (by gcongr)
      _ = _ := by unfold c; ring
  have hTraceB : B.trace=0 := by
    change (ginibreMicroscopicLinearSource a D (Y i)).trace=0
    rw [trace_ginibreMicroscopicLinearSource,show D.trace=0 from hD,star_zero,mul_zero,mul_zero,add_zero]
  have hLin : (B*R).trace=(B*Γ⁻¹).trace+(B*L).trace := by
    simp only [R,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_add,Matrix.trace_sub,hTraceB,sub_zero]
  have hSource : S=(ε:ℂ)*(B*Γ⁻¹).trace+(ε:ℂ)^2*(U₀*Γ⁻¹*Dᴴ).trace := by
    have hScalar : (ginibreRingRadialShift (fun _ ↦ a) Y i).trace = (‖a‖^2:ℝ) • Γ⁻¹.trace := by
      simpa only [Γ,Complex.ofReal_zero,zero_mul,add_zero,zero_pow (by decide : (2:ℕ)≠0)] using
        trace_ginibreRingRadialShift_microscopic a 0 d Y i hInv.1
    unfold S
    rw [trace_ginibreRingRadialShift_microscopic a ε d Y i hInv.1,hScalar]
    change (‖a‖^2:ℝ) • Γ⁻¹.trace+(ε:ℂ)*(B*Γ⁻¹).trace+(ε:ℂ)^2*(U₀*Γ⁻¹*Dᴴ).trace-
      (‖a‖^2:ℝ) • Γ⁻¹.trace = _
    abel
  change ‖S+(ε:ℂ)*(B*L).trace‖≤_
  rw [hSource,show ((ε:ℂ)*(B*Γ⁻¹).trace+(ε:ℂ)^2*(U₀*Γ⁻¹*Dᴴ).trace)+
    (ε:ℂ)*(B*L).trace=(ε:ℂ)*(B*R).trace+(ε:ℂ)^2*(U₀*Γ⁻¹*Dᴴ).trace by rw [hLin]; ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hε]
  have hb : 0≤b := by unfold b; positivity
  have hc : 0≤c := by unfold c; positivity
  calc
    _ ≤ ε*(b*r^2)+ε^2*c := by gcongr
    _ ≤ _ := by
      have hdif : 0≤(1+c)*(ε*r^2)+(1+b)*ε^2 := by positivity
      nlinarith only [hdif]

set_option maxHeartbeats 6200000 in
theorem exists_crossoverBulkMicroscopicRadialSource_intactRuns_le (hk : 0<k)
    {A V : ℝ} (hA : 0≤A) (hV : 0≤V) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ {l : ℕ},3≤l+1 →
      ∀ (a : ℂ) (d : Fin k→ℂ) (Y : J[l]→U), ‖a‖≤A → ‖d‖≤V →
      (Matrix.diagonal d).trace=0 → ∀ (I : Finset J[l]) (Ξ : J[l]→M)
      (hΞ : ∀ i, (Ξ i).IsHermitian),
      (∀ i, ginibreMatrixOperatorNorm (Ξ i)≤δ) →
      (∀ i∈I,
        ginibreRingAngularIncrement Y ((finRotate (l+1)).symm i)=
          ginibreHermitianExponential (Ξ ((finRotate (l+1)).symm i)) (hΞ _) ∧
        ginibreRingAngularIncrement Y i=ginibreHermitianExponential (Ξ i) (hΞ i)) →
      ∀ ε : ℝ,0≤ε →
      ‖∑ i ∈ I, ((ginibreRingRadialShift (fun v ↦ a+(ε:ℂ)*d v) Y i).trace -
        (ginibreRingRadialShift (fun _ ↦ a) Y i).trace)‖ ≤
      C*(ε*((Finset.univ \ I).card:ℝ)+ε*(∑ i, (ginibreMatrixOperatorNorm (Ξ i))^2)+
        (l+1:ℝ)*ε^2) := by
  obtain ⟨δ,C,hδ,hδ₁,hC,H⟩ := exists_crossoverBulkMicroscopicRadialSource_pair_error hk hA hV
  let b := (k:ℝ)^2*(A*((k:ℝ)^2+1)*V)
  have hb : 0≤b := by unfold b; positivity
  refine ⟨δ,1+2*C+2*b,hδ,by positivity,?_⟩
  classical
  intro l hL a d Y ha hd hD I Ξ hΞ hSmall hSteps ε hε
  let D := Matrix.diagonal d
  let p := (finRotate (l+1)).symm
  let J := Finset.univ \ I
  let u (i : J[l]) := ginibreMatrixOperatorNorm (Ξ i)
  let r (i : J[l]) := max (u (p i)) (u i)
  let B (i : J[l]) := ginibreMicroscopicLinearSource a D (Y i)
  let t (i : J[l]) := (B i*Ξ i).trace
  let f (i : J[l]) := (B i*ginibreAngularDevLinear (Ξ (p i)) (Ξ i)).trace
  let S (i : J[l]) := (ginibreRingRadialShift (fun v ↦ a+(ε:ℂ)*d v) Y i).trace -
    (ginibreRingRadialShift (fun _ ↦ a) Y i).trace
  have hu (i : J[l]) : 0≤u i := by
    open scoped Matrix.Norms.Operator in
      exact norm_nonneg (Ξ i)
  have hR (i : J[l]) : r i^2≤u (p i)^2+u i^2 := by
    rcases le_total (u (p i)) (u i) with h | h
    · change (max (u (p i)) (u i))^2≤_
      rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · change (max (u (p i)) (u i))^2≤_
      rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hTr (i : J[l]) : ‖t i‖≤b := by
    have hDnorm : ‖D‖≤V := by simpa only [D,Matrix.norm_diagonal] using hd
    have hB : ‖B i‖≤A*((k:ℝ)^2+1)*V := by
      refine (norm_bulkLinearSource_le a D (Y i)).trans ?_
      gcongr
    have hξ : ‖Ξ i‖≤1 := (norm_le_ginibreMatrixOperatorNorm _).trans ((hSmall i).trans hδ₁)
    exact (norm_trace_mul_le _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hξ
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hShift (i : J[l]) (hi : i∈I) :
      (B i*Ξ (p i)).trace=t (p i) := by
    have h := (hSteps i hi).1
    change (Y (p i))⁻¹*Y (finRotate (l+1) (p i)) = _ at h
    rw [show finRotate (l+1) (p i)=i from Equiv.apply_symm_apply _ _] at h
    have hh : Y i=Y (p i)*ginibreHermitianExponential (Ξ (p i)) (hΞ _) := by
      rw [← h,mul_inv_cancel_left]
    change (ginibreMicroscopicLinearSource a D (Y i)*Ξ (p i)).trace = _
    rw [hh]
    exact trace_ginibreMicroscopicLinearSource_increment a D (Ξ (p i)) (hΞ _) (Y (p i))
  have hDiff (i : J[l]) (hi : i∈I) : f i=(Complex.I/3)*(t (p i)-t i) := by
    simp only [f,ginibreAngularDevLinear,Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sub,
      Matrix.trace_sub,hShift i hi,smul_eq_mul,t]
  have hZero : ∑ i, (t (p i)-t i)=0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp p t,sub_self]
  have hBoundary : ‖∑ i ∈ I, (t (p i)-t i)‖≤2*b*(J.card:ℝ) := by
    have hSum := Finset.sum_sdiff (s₂:=Finset.univ) (f:=fun i ↦ t (p i)-t i)
      (Finset.subset_univ I)
    have hI : (∑ i ∈ I,(t (p i)-t i))=-(∑ i ∈ J,(t (p i)-t i)) := by
      change (∑ i ∈ J,(t (p i)-t i))+(∑ i ∈ I,(t (p i)-t i))=_ at hSum
      rw [hZero] at hSum
      exact eq_neg_of_add_eq_zero_right hSum
    rw [hI,norm_neg]
    calc
      _ ≤ ∑ i ∈ J, ‖t (p i)-t i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ J, (2*b) := Finset.sum_le_sum fun i _ ↦
        (norm_sub_le _ _).trans (by linarith only [hTr i,hTr (p i)])
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  have hTelescopes : ‖∑ i ∈ I,f i‖≤2*b*(J.card:ℝ) := by
    have h := Finset.sum_congr rfl (fun i hi ↦ hDiff i hi)
    rw [h,← Finset.mul_sum,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hBoundary
    norm_num [norm_div,Complex.norm_I]
  have hError (i : J[l]) (hi : i∈I) : ‖S i+(ε:ℂ)*f i‖≤C*(ε*r i^2+ε^2) :=
    H hL a d Y ha hd hD i (Ξ (p i)) (Ξ i) (hΞ _) (hΞ i) (hSteps i hi).1 (hSteps i hi).2 _
      ((hu i).trans (le_max_right _ _)) (max_le (hSmall _) (hSmall _)) (le_max_left _ _)
      (le_max_right _ _) ε hε
  have hRSum : (∑ i ∈ I,r i^2)≤2*(∑ i,u i^2) := by
    calc
      _ ≤ ∑ i ∈ I,(u (p i)^2+u i^2) := Finset.sum_le_sum fun i _ ↦ hR i
      _ ≤ ∑ i,(u (p i)^2+u i^2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
      _ = _ := by rw [Finset.sum_add_distrib,Equiv.sum_comp p (fun i ↦ u i^2),two_mul]
  have hCount : (I.card:ℝ)≤(l+1:ℝ) := by exact_mod_cast (I.card_le_univ.trans_eq (by simp))
  have hErrSum : ‖∑ i ∈ I,(S i+(ε:ℂ)*f i)‖ ≤ C*(2*ε*(∑ i,u i^2)+(l+1:ℝ)*ε^2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hError).trans ?_)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left hRSum hε).trans_eq (by ring)
    · exact mul_le_mul_of_nonneg_right hCount (sq_nonneg _)
  rw [show (∑ i ∈ I,S i)=(∑ i ∈ I,(S i+(ε:ℂ)*f i))-(ε:ℂ)*(∑ i ∈ I,f i) by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,add_sub_cancel_right]]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hε]
  refine (add_le_add hErrSum (mul_le_mul_of_nonneg_left hTelescopes hε)).trans ?_
  have h₁ : 0≤ε*(J.card:ℝ) := by positivity
  have h₂ : 0≤ε*(∑ i,u i^2) := by positivity
  have h₃ : 0≤(l+1:ℝ)*ε^2 := by positivity
  nlinarith only [mul_nonneg h₁ (by linarith : 0≤1+2*C),mul_nonneg h₂ (by linarith : 0≤1+2*b),
    mul_nonneg h₃ (by linarith : 0≤1+C+2*b)]

end NHBandPoisson
