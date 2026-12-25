module

public import NHBandPoisson.CrossoverExtensiveMarkedStability
public import NHBandPoisson.GinibreRadialAngularChart

/-! The traceless microscopic offsets make the linear radial update
invisible to the extensive determinant at a nonzero bulk center. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Kronecker Topology Matrix.Norms.L2Operator ComplexConjugate

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "I[" l "]" => (J[l]×(F×F))
local notation "S[" l "]" => (I[l]⊕I[l])
local notation "A[" l "]" => Matrix S[l] S[l] ℂ

set_option maxHeartbeats 3400000 in
theorem norm_and_trace_crossoverBulkRadialShift_sub_scalar
    (a : ℂ) (d : F→ℂ) (hD : (Matrix.diagonal d).trace=0) {ε : ℝ} (hε : 0≤ε)
    (y : J[l]→U) (i : J[l]) (hΓ : IsUnit (ginibreRingRadialAngularFactor y i).det) :
    let D := Matrix.diagonal d
    let Γ := (ginibreRingRadialAngularFactor y i)⁻¹
    let X := ginibreRingRadialShift (fun j ↦ a+(ε:ℂ)*d j) y i-ginibreRingRadialShift (fun _ ↦ a) y i
    let u := 2*ε*‖a‖*‖D‖
    let v := ε^2*‖D‖^2*‖Γ‖
    ‖X‖≤u*‖Γ‖+v ∧ ‖X.trace‖≤(k+1:ℝ)*(u*‖Γ-1‖+v) := by
  intro D Γ X u v
  let U₀ := (y i).val
  let A₀ := a • (1:M)
  let Z := U₀*Γ
  let R := D*Z*Dᴴ*U₀ᴴ
  let L₁ := D*(U₀*Γ*U₀ᴴ)
  let L₂ := U₀*Γ*Dᴴ*U₀ᴴ
  have hU : U₀*U₀ᴴ=1 := complexUnitary_mul_conjTranspose (y i)
  have hUi : U₀ᴴ*U₀=1 := complexUnitary_conjTranspose_mul (y i)
  have hZ : Matrix.diagonal (fun j ↦ a+(ε:ℂ)*d j)=A₀+(ε:ℂ) • D := by
    ext p q
    by_cases hp : p=q <;> simp [A₀,D,hp]
  have hA : Matrix.diagonal (fun _ : F ↦ a)=A₀ := by
    ext p q
    by_cases hp : p=q <;> simp [A₀,hp]
  have hX : X=((ε:ℂ)*star a) • L₁+((ε:ℂ)*a) • L₂+((ε:ℂ)^2) • R := by
    unfold X
    rw [ginibreRingRadialShift_eq_angularInverse _ _ _ hΓ,ginibreRingRadialShift_eq_angularInverse _ _ _ hΓ,hZ,hA]
    change (A₀+(ε:ℂ) • D)*Z*(A₀+(ε:ℂ) • D)ᴴ*U₀ᴴ-A₀*Z*A₀ᴴ*U₀ᴴ=_
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,A₀,Matrix.conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one,smul_smul,Z,L₁,L₂,R]
    rw [show (ε:ℂ)^2=(ε:ℂ)*(ε:ℂ) by ring]
    simp only [← Matrix.mul_assoc]
    simp only [smul_add,smul_smul, mul_comm ((starRingEnd ℂ) a) (ε:ℂ)]
    abel
  have hU₁ : ‖U₀‖=1 := CStarRing.norm_coe_unitary (y i)
  have hUh : ‖U₀ᴴ‖=1 := by rw [Matrix.l2_opNorm_conjTranspose,hU₁]
  have hR : ‖R‖≤‖D‖^2*‖Γ‖ := by
    unfold R Z
    calc
      _ ≤ ‖D‖*(‖U₀‖*‖Γ‖)*‖Dᴴ‖*‖U₀ᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)))
            (norm_nonneg _))) (norm_nonneg _))
      _ = _ := by rw [Matrix.l2_opNorm_conjTranspose,hU₁,hUh]; ring
  have hL₁ : ‖L₁‖≤‖D‖*‖Γ‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq
      (by rw [hU₁,hUh,one_mul,mul_one]))
  have hL₂ : ‖L₂‖≤‖D‖*‖Γ‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq ?_)
    rw [Matrix.l2_opNorm_conjTranspose,hU₁,hUh,one_mul,mul_one,mul_comm]
  have hTr (A : M) : ‖A.trace‖≤(k+1:ℝ)*‖A‖ := by
    calc
      _ ≤ ∑ j : F,‖A j j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : F,‖A‖ := Finset.sum_le_sum fun j _ ↦ norm_entry_le_ginibreL2OperatorNorm A j j
      _ = _ := by simp [nsmul_eq_mul]
  have hL₁' : ‖L₁.trace‖≤(k+1:ℝ)*(‖D‖*‖Γ-1‖) := by
    have he : L₁=D*(U₀*(Γ-1)*U₀ᴴ)+D := by
      unfold L₁
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hU,Matrix.mul_sub,Matrix.mul_one]
      abel
    rw [he,Matrix.trace_add,hD,add_zero]
    refine (hTr _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (by positivity))
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq
      (by rw [hU₁,hUh,one_mul,mul_one]))
  have hL₂' : ‖L₂.trace‖≤(k+1:ℝ)*(‖D‖*‖Γ-1‖) := by
    have he : L₂.trace=((Γ-1)*Dᴴ).trace := by
      unfold L₂
      rw [Matrix.trace_mul_comm _ U₀ᴴ,← Matrix.mul_assoc U₀ᴴ _ Dᴴ,← Matrix.mul_assoc U₀ᴴ U₀ Γ,hUi,
        Matrix.one_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_conjTranspose,hD,
        star_zero,sub_zero]
    rw [he]
    exact (hTr _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans_eq
      (by rw [Matrix.l2_opNorm_conjTranspose,mul_comm])) (by positivity))
  have hD₁ : ‖((ε:ℂ)*star a)‖=ε*‖a‖ := by rw [norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg hε]
  have hD₂ : ‖((ε:ℂ)*a)‖=ε*‖a‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hε]
  have hD₃ : ‖(ε:ℂ)^2‖=ε^2 := by rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hε]
  constructor
  · rw [hX]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_smul,hD₁,hD₂,hD₃]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hL₁ (by positivity))
      (mul_le_mul_of_nonneg_left hL₂ (by positivity))) (mul_le_mul_of_nonneg_left hR (sq_nonneg _))).trans_eq
      (by unfold u v; ring)
  · rw [hX,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_smul,hD₁,hD₂,hD₃]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hL₁' (by positivity))
      (mul_le_mul_of_nonneg_left hL₂' (by positivity))) (mul_le_mul_of_nonneg_left
        ((hTr R).trans (mul_le_mul_of_nonneg_left hR (by positivity))) (sq_nonneg _))).trans_eq
      (by unfold u v; ring)


set_option maxHeartbeats 4900000 in
theorem tendsto_det_crossoverBulkRadialShift_ratio_movingOffsets
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ) {δ K M₀ : ℝ}
    (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hK : 0≤K) (hM₀ : 0≤M₀)
    (d : ℕ→F→ℂ) (hD : ∀ n,(Matrix.diagonal (d n)).trace=0)
    {Q : ℝ} (hQ : 0≤Q) (hNorm : ∀ n,‖Matrix.diagonal (d n)‖≤Q)
    (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n) (hScale : ∀ᶠ n in atTop,ε n≤M₀/(l n+1:ℝ))
    (u : ∀ n,J[l n]→U) (η : ℕ→ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hChart : ∀ᶠ n in atTop,∀ i,IsUnit (ginibreRingRadialAngularFactor (u n) i).det ∧
      ‖(ginibreRingRadialAngularFactor (u n) i)⁻¹-1‖≤η n)
    (g h S : ∀ n,J[l n]→M) :
    let G n := ginibreRingGaugedAugmented (g n) (h n)
      (fun i ↦ S n i-ginibreRingRadialShift (fun _ ↦ a n) (u n) i) (u n) (a n)
    let G' n := ginibreRingGaugedAugmented (g n) (h n)
      (fun i ↦ S n i-ginibreRingRadialShift (fun j ↦ a n+(ε n:ℂ)*d n j) (u n) i) (u n) (a n)
    let A n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    (∀ᶠ n in atTop,IsUnit (G n).det ∧ ‖(G n)⁻¹‖≤K) →
    Tendsto (fun n ↦ ‖(G n)⁻¹-(A n)⁻¹‖) atTop (𝓝 0) →
    Tendsto (fun n ↦ (G' n).det/(G n).det) atTop (𝓝 1) := by
  intro G G' A hG hFreeze
  let L n := (l n+1:ℝ)
  let U₀ := 2*M₀*Q
  let V := 2*M₀^2*Q^2
  let C := K+2*U₀+V
  let ξ n := (k+1:ℝ)*(U₀*η n+V*(L n)⁻¹)
  let E n i := ginibreRingRadialShift (fun _ ↦ a n) (u n) i-
    ginibreRingRadialShift (fun j ↦ a n+(ε n:ℂ)*d n j) (u n) i
  have hL (n : ℕ) : 0<L n := by unfold L; positivity
  have hL₁ (n : ℕ) : 1≤L n := by unfold L; linarith only [Nat.cast_nonneg (α:=ℝ) (l n)]
  have hTop : Tendsto L atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hl)
  have hV : 0≤V := by unfold V; positivity
  have hU : 0≤U₀ := by unfold U₀; positivity
  have hC : 0≤C := by unfold C; positivity
  have hξ : Tendsto ξ atTop (𝓝 0) := by
    simpa only [ξ,mul_zero,add_zero,Function.comp_apply] using ((hη.const_mul U₀).add
      ((tendsto_inv_atTop_zero.comp hTop).const_mul V)).const_mul (k+1:ℝ)
  have hB : ∀ᶠ n in atTop,∀ i,‖E n i‖≤C/L n ∧ ‖(E n i).trace‖≤ξ n/L n := by
    filter_upwards [hScale,hChart,hη.eventually_le_const zero_lt_one] with n hn hΓ hη₁ i
    let Γ := (ginibreRingRadialAngularFactor (u n) i)⁻¹
    have hΓ₁ : ‖Γ‖≤2 := by
      rw [show Γ=(Γ-1)+(1:M) by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith only [(hΓ i).2,hη₁]
    have ha₁ : ‖a n‖≤1 := le_of_sq_le_sq (by nlinarith only [hδ,ha n]) zero_le_one
    have hη₀ : 0≤η n := (norm_nonneg _).trans (hΓ i).2
    obtain ⟨h₁,h₂⟩ := norm_and_trace_crossoverBulkRadialShift_sub_scalar (a n) (d n) (hD n)
      (hε n) (u n) i (hΓ i).1
    have hE : ginibreRingRadialShift (fun j ↦ a n+(ε n:ℂ)*d n j) (u n) i-
        ginibreRingRadialShift (fun _ ↦ a n) (u n) i=-(E n i) := by unfold E; abel
    rw [hE,norm_neg] at h₁
    rw [hE,Matrix.trace_neg,norm_neg] at h₂
    change ‖E n i‖≤2*ε n*‖a n‖*‖Matrix.diagonal (d n)‖*‖Γ‖+(ε n)^2*‖Matrix.diagonal (d n)‖^2*‖Γ‖ at h₁
    change ‖(E n i).trace‖≤(k+1:ℝ)*(2*ε n*‖a n‖*‖Matrix.diagonal (d n)‖*‖Γ-1‖+(ε n)^2*‖Matrix.diagonal (d n)‖^2*‖Γ‖) at h₂
    have hDiag₀ : 0≤‖Matrix.diagonal (d n)‖ := norm_nonneg _
    have hLin : 2*ε n*‖a n‖*‖Matrix.diagonal (d n)‖≤U₀/L n := by
      have h := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hn two_pos.le) ha₁ (norm_nonneg _) (by positivity))
        (hNorm n) hDiag₀ (by positivity)
      convert h using 1
      unfold U₀
      ring
    have hQuad : (ε n)^2*‖Matrix.diagonal (d n)‖^2*‖Γ‖≤V/(L n)^2 := by
      have h := mul_le_mul (mul_le_mul
        (pow_le_pow_left₀ (hε n) hn 2) (pow_le_pow_left₀ hDiag₀ (hNorm n) 2)
        (sq_nonneg _) (sq_nonneg _)) hΓ₁ (norm_nonneg _) (by positivity)
      refine h.trans_eq ?_
      change (M₀/L n)^2*Q^2*2=V/(L n)^2
      unfold V
      ring
    have hLInv : (L n)⁻¹≤1 := inv_le_one_of_one_le₀ (hL₁ n)
    constructor
    · refine h₁.trans ((add_le_add (mul_le_mul hLin hΓ₁ (norm_nonneg _) (by positivity)) hQuad).trans ?_)
      have hQ : V/(L n)^2≤V/L n := by
        rw [div_eq_mul_inv,← inv_pow,pow_two,← mul_assoc,div_eq_mul_inv V]
        exact mul_le_of_le_one_right (by positivity) hLInv
      calc
        _ ≤ (U₀/L n)*2+V/L n := add_le_add le_rfl hQ
        _ = (2*U₀+V)/L n := by ring
        _ ≤ C/L n := div_le_div_of_nonneg_right (by unfold C; linarith only [hK]) (hL n).le
    · have hh : 2*ε n*‖a n‖*‖Matrix.diagonal (d n)‖*‖Γ-1‖≤(U₀/L n)*η n :=
        mul_le_mul hLin (hΓ i).2 (norm_nonneg _) (by positivity)
      refine h₂.trans ((mul_le_mul_of_nonneg_left (add_le_add hh hQuad) (show 0≤(k+1:ℝ) by positivity)).trans_eq ?_)
      unfold ξ
      ring
  have hDet := tendsto_det_crossoverExtensiveRadialUpdate_ratio l hl a hδ ha hC G E ξ hξ
    (hG.mono fun _ hg ↦ ⟨hg.1,hg.2.trans (by unfold C; linarith only [hU,hV])⟩) hFreeze hB
  refine hDet.congr fun n ↦ ?_
  have h : G' n-G n=crossoverExtensiveRadialUpdate (E n) := by
    have he (i : J[l n]) :
        (S n i-ginibreRingRadialShift (fun j ↦ a n+(ε n:ℂ)*d n j) (u n) i)-
          (S n i-ginibreRingRadialShift (fun _ ↦ a n) (u n) i)=E n i := by unfold E; abel
    unfold G' G
    rw [ginibreRingGaugedAugmented_sub_radial]
    exact congrArg crossoverExtensiveRadialUpdate (funext he)
  rw [← h,add_sub_cancel]

set_option maxHeartbeats 4900000 in
theorem tendsto_det_crossoverBulkRadialShift_ratio
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ) {δ K M₀ : ℝ}
    (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hK : 0≤K) (hM₀ : 0≤M₀)
    (d : F→ℂ) (hD : (Matrix.diagonal d).trace=0)
    (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n) (hScale : ∀ᶠ n in atTop,ε n≤M₀/(l n+1:ℝ))
    (u : ∀ n,J[l n]→U) (η : ℕ→ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hChart : ∀ᶠ n in atTop,∀ i,IsUnit (ginibreRingRadialAngularFactor (u n) i).det ∧
      ‖(ginibreRingRadialAngularFactor (u n) i)⁻¹-1‖≤η n)
    (g h S : ∀ n,J[l n]→M) :
    let G n := ginibreRingGaugedAugmented (g n) (h n)
      (fun i ↦ S n i-ginibreRingRadialShift (fun _ ↦ a n) (u n) i) (u n) (a n)
    let G' n := ginibreRingGaugedAugmented (g n) (h n)
      (fun i ↦ S n i-ginibreRingRadialShift (fun j ↦ a n+(ε n:ℂ)*d j) (u n) i) (u n) (a n)
    let A n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    (∀ᶠ n in atTop,IsUnit (G n).det ∧ ‖(G n)⁻¹‖≤K) →
    Tendsto (fun n ↦ ‖(G n)⁻¹-(A n)⁻¹‖) atTop (𝓝 0) →
    Tendsto (fun n ↦ (G' n).det/(G n).det) atTop (𝓝 1) :=
  tendsto_det_crossoverBulkRadialShift_ratio_movingOffsets l hl a hδ ha hK hM₀ (fun _ ↦ d) (fun _ ↦ hD) (norm_nonneg _) (fun _ ↦ le_rfl)
    ε hε hScale u η hη hChart g h S

end NHBandPoisson
