module

public import NHBandPoisson.GinibreRingAugmentedInverse
public import NHBandPoisson.GinibreLocalSpecialContinuity

/-! Small relative increments and radial deviations give the entry
tolerance needed by the local inverse estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)

private theorem norm_ginibreLocalProduct_error {x x₀ y y₀ : ℂ} {s b d : ℝ}
    (hx : ‖x-x₀‖≤s) (hy : ‖y‖≤1) (hx₀ : ‖x₀‖≤b) (hy₀ : ‖y-y₀‖≤d) :
    ‖x*y-x₀*y₀‖≤s+b*d := by
  have h : x*y-x₀*y₀=(x-x₀)*y+x₀*(y-y₀) := by ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₁ : ‖x-x₀‖*‖y‖≤s := (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx
  exact add_le_add h₁ (mul_le_mul hx₀ hy₀ (norm_nonneg _) ((norm_nonneg _).trans hx₀))

private theorem norm_ginibreLocal_if_sub_if {p : Prop} [Decidable p] (x y : ℂ) {s : ℝ}
    (h : p → ‖x-y‖≤s) (hs : 0≤s) :
    ‖(if p then x else 0)-(if p then y else 0)‖≤s := by
  split_ifs with hp
  · exact h hp
  · simpa only [sub_zero,norm_zero] using hs

private theorem norm_ginibreLocal_add_sub_add (a b c d : ℂ) :
    ‖(a+b)-(c+d)‖≤‖a-c‖+‖b-d‖ := by
  rw [show (a+b)-(c+d)=(a-c)+(b-d) by ring]
  exact norm_add_le _ _

set_option maxHeartbeats 9500000 in
theorem exists_ginibreRingGaugedAugmented_entry_near (k : ℕ) (hk : 0<k) {ε : ℝ} (hε : 0<ε) :
    ∃ d : ℝ, 0<d ∧ ∀ l : ℕ, ∀ a : ℂ, ‖a‖≤1 →
      ∀ (g h R : Fin (l+1) → M[k]) (u : Fin (l+1) → U[k]),
      (∀ i, ‖g i-1‖≤d) → (∀ i, ‖h i-1‖≤d) →
      (∀ i, ‖R i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤d) →
      (∀ i j, cyclicBlockDistance i j≤1 → ‖ginibreRingRelativeUnitary u i j-1‖≤d) →
      let A₀ := ginibreRingGaugedAugmentedFlat l k a
      let T := ginibreRingGaugedAugmented g h R u a
      ∀ i j, ‖(T-A₀) i j‖≤ε := by
  let s := ε/8
  have hs : 0<s := by unfold s; positivity
  obtain ⟨d₀,hd₀,hLoc⟩ := exists_ginibreLocalSpecialCoefficients_near (F:=F[k]) hs
  let L₀ := ginibreLocalSpecialThetaLeft (1:M[k]) 1
  let R₀ := ginibreLocalSpecialThetaRight (1:M[k]) 1
  let B₀ := ginibreLocalSpecialEdgeCovariance (1:M[k]) 1
  let Q := 1+‖L₀‖+‖R₀‖+‖B₀‖
  have hQ : 1≤Q := by
    unfold Q
    linarith only [norm_nonneg L₀,norm_nonneg R₀,norm_nonneg B₀]
  have hQ' : 0<Q := zero_lt_one.trans_le hQ
  let d := min d₀ (min s (s/Q))
  have hd : 0<d := lt_min hd₀ (lt_min hs (by positivity))
  have hds : d≤s := (min_le_right _ _).trans (min_le_left _ _)
  have hdQ : Q*d≤s := by
    have hh : d≤s/Q := (min_le_right _ _).trans (min_le_right _ _)
    rw [mul_comm]
    exact (le_div_iff₀ hQ').mp hh
  refine ⟨d,hd,?_⟩
  intro l a ha g h R u hg hh hR hU A₀ T
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let L := fun i ↦ ginibreLocalSpecialThetaLeft (g i) (h i)
  let C := fun i ↦ ginibreLocalSpecialThetaRight (g i) (h i)
  let B := fun i ↦ ginibreLocalSpecialEdgeCovariance (g i) (h i)
  let rel := ginibreRingRelativeUnitary u
  let Fr : Fin (l+1) → M[k] := fun _ ↦ 1
  let N := fun i j ↦ ginibreRingLocalTheta g h i j
  let N₀ := fun i j ↦ ginibreRingLocalTheta Fr Fr i j
  let p := finRotate (l+1)
  have hData (i : Fin (l+1)) : ‖L i-L₀‖≤s ∧ ‖C i-R₀‖≤s ∧ ‖B i-B₀‖≤s :=
    hLoc (g i) (h i) ((hg i).trans (min_le_left _ _)) ((hh i).trans (min_le_left _ _))
  have hLE (i : Fin (l+1)) (c f : Fin k) : ‖L i c f-L₀ c f‖≤s :=
    (norm_entry_le_ginibreL2OperatorNorm (L i-L₀) c f).trans (hData i).1
  have hCE (i : Fin (l+1)) (c f : Fin k) : ‖C i c f-R₀ c f‖≤s :=
    (norm_entry_le_ginibreL2OperatorNorm (C i-R₀) c f).trans (hData i).2.1
  have hBE (i : Fin (l+1)) (c f : Fin k ⊕ Fin k) : ‖B i c f-B₀ c f‖≤s :=
    (norm_entry_le_ginibreL2OperatorNorm (B i-B₀) c f).trans (hData i).2.2
  have hB₀ (c f : Fin k ⊕ Fin k) : ‖B₀ c f‖≤Q :=
    (norm_entry_le_ginibreL2OperatorNorm B₀ _ _).trans (by
      unfold Q
      linarith only [norm_nonneg L₀,norm_nonneg R₀])
  have hRel1 (i j : Fin (l+1)) (c f : Fin k) : ‖rel i j c f‖≤1 := by
    refine (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans ?_
    have hp : rel i j=((u i*(u j)⁻¹).val) := rfl
    rw [hp,CStarRing.norm_coe_unitary]
  have hOne (c f : Fin k) : ‖(1:M[k]) c f‖≤1 :=
    (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans_eq norm_one
  have hRelD (i j : Fin (l+1)) (c f : Fin k) (hdist : cyclicBlockDistance i j≤1) :
      ‖rel i j c f-(1:M[k]) c f‖≤d :=
    (norm_entry_le_ginibreL2OperatorNorm (rel i j-1) c f).trans (hU i j hdist)
  have hNB (i j : Fin (l+1)) (c f : Fin k) : ‖N i j c f-N₀ i j c f‖≤s+s := by
    change ‖ginibreRingLocalTheta g h i j c f-ginibreRingLocalTheta Fr Fr i j c f‖≤_
    unfold ginibreRingLocalTheta Fr
    simp only [Matrix.add_apply,Matrix.ite_apply,Matrix.zero_apply]
    refine (norm_ginibreLocal_add_sub_add _ _ _ _).trans (add_le_add ?_ ?_)
    · exact norm_ginibreLocal_if_sub_if _ _ (fun _ ↦ hLE i c f) hs.le
    · exact norm_ginibreLocal_if_sub_if _ _ (fun _ ↦ hCE i c f) hs.le
  have hN₀ (i j : Fin (l+1)) (c f : Fin k) : ‖N₀ i j c f‖≤Q := by
    change ‖ginibreRingLocalTheta Fr Fr i j c f‖≤_
    unfold ginibreRingLocalTheta Fr
    simp only [Matrix.add_apply,Matrix.ite_apply,Matrix.zero_apply]
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖(if j=(finRotate (l+1)).symm i then L₀ c f else 0)‖≤‖L₀‖ := by
      split_ifs <;> simp [norm_entry_le_ginibreL2OperatorNorm]
    have h₂ : ‖(if j=i then R₀ c f else 0)‖≤‖R₀‖ := by
      split_ifs <;> simp [norm_entry_le_ginibreL2OperatorNorm]
    exact (add_le_add h₁ h₂).trans (by
      unfold Q
      linarith only [norm_nonneg B₀])
  have hN₀Zero (i j : Fin (l+1)) (c f : Fin k) (hfar : 1<cyclicBlockDistance i j) :
      N₀ j i c f=0 := by
    have h₁ : i≠j := fun he ↦ by simp [he,cyclicBlockDistance_self] at hfar
    have h₂ : i≠p.symm j := fun he ↦ by
      have hj : j=p i := by rw [he,Equiv.apply_symm_apply]
      exact (not_le_of_gt hfar) (by rw [hj]; exact cyclicBlockDistance_finRotate_le i)
    simp only [N₀,ginibreRingLocalTheta,h₁,h₂,ite_false,add_zero,Matrix.zero_apply,p]
  let z := ((1-‖a‖^2:ℝ):ℂ) • (1:M[k])
  change ∀ i j, ‖(T-A₀) i j‖≤ε
  rintro (⟨i,c,d₁⟩|⟨i,c,d₁⟩) (⟨j,f,e₁⟩|⟨j,f,e₁⟩)
  · change ‖(if i=j ∧ c=f then R i d₁ e₁ else 0)-(if i=j ∧ c=f then z d₁ e₁ else 0)‖≤ε
    apply (norm_ginibreLocal_if_sub_if _ _ ?_ hs.le).trans (by unfold s; linarith)
    intro _
    exact (norm_entry_le_ginibreL2OperatorNorm (R i-z) d₁ e₁).trans ((hR i).trans hds)
  · change ‖a*N i j c f*(1:M[k]) d₁ e₁-a*N₀ i j c f*(1:M[k]) d₁ e₁‖≤ε
    rw [show a*N i j c f*(1:M[k]) d₁ e₁-a*N₀ i j c f*(1:M[k]) d₁ e₁=
      a*(N i j c f-N₀ i j c f)*(1:M[k]) d₁ e₁ by ring,norm_mul,norm_mul]
    have h₁ := mul_le_of_le_one_left (norm_nonneg (N i j c f-N₀ i j c f)) ha
    have h₂ := mul_le_of_le_one_right (mul_nonneg (norm_nonneg a) (norm_nonneg (N i j c f-N₀ i j c f)))
      (hOne d₁ e₁)
    exact h₂.trans (h₁.trans ((hNB i j c f).trans (by unfold s; linarith)))
  · change ‖(-star a)*star (N j i f c)*rel i j d₁ e₁ -
      (-star a)*star (N₀ j i f c)*ginibreRingRelativeUnitary (fun _ ↦ (1:U[k])) i j d₁ e₁‖≤ε
    have hflat : ginibreRingRelativeUnitary (fun _ ↦ (1:U[k])) i j=1 :=
      ginibreRingRelativeUnitary_self (fun _ ↦ 1) i
    rw [hflat,mul_assoc,mul_assoc,← mul_sub,norm_mul,norm_neg,norm_star]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
    have hDiff : ‖star (N j i f c)-star (N₀ j i f c)‖≤s+s := by
      rw [← star_sub,norm_star]
      exact hNB j i f c
    by_cases ht : cyclicBlockDistance i j≤1
    · have h := norm_ginibreLocalProduct_error (b:=Q) hDiff (hRel1 i j d₁ e₁)
        (by rw [norm_star]; exact hN₀ j i f c) (hRelD i j d₁ e₁ ht)
      exact h.trans (by unfold s at *; linarith only [hdQ,hε])
    · have hz := hN₀Zero i j f c (lt_of_not_ge ht)
      simp only [hz,star_zero,zero_mul,sub_zero,norm_mul,norm_star]
      have h := hNB j i f c
      rw [hz,sub_zero] at h
      exact (mul_le_of_le_one_right (norm_nonneg _) (hRel1 i j d₁ e₁)).trans (h.trans (by unfold s; linarith))
  · have ht (i j : Fin (l+1)) (c₁ f₁ : Fin k ⊕ Fin k)
        (t : Fin (l+1)) (hnear : cyclicBlockDistance i j≤1) :
        ‖B t c₁ f₁*rel i j d₁ e₁-B₀ c₁ f₁*(1:M[k]) d₁ e₁‖≤s+s :=
      (norm_ginibreLocalProduct_error (hBE t c₁ f₁) (hRel1 i j d₁ e₁) (hB₀ _ _)
        (hRelD i j d₁ e₁ hnear)).trans (add_le_add le_rfl hdQ)
    have htf (t : Fin (l+1)) (c₁ f₁ : Fin k ⊕ Fin k) :
        ‖B t c₁ f₁*(1:M[k]) d₁ e₁-B₀ c₁ f₁*(1:M[k]) d₁ e₁‖≤s := by
      rw [← sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hOne d₁ e₁)).trans (hBE _ _ _)
    let e := (⟨i,c,d₁⟩ : Fin (l+1) × (Fin k × Fin k))
    let e' := (⟨j,f,e₁⟩ : Fin (l+1) × (Fin k × Fin k))
    change ‖ginibreRingGaugedEdgeMatrix g h u e e'-
      ginibreRingGaugedEdgeMatrix Fr Fr (fun _ ↦ 1) e e'‖≤ε
    unfold ginibreRingGaugedEdgeMatrix Fr
    have he' (v w : Fin (l+1)) :
        ginibreRingRelativeUnitary (fun _ ↦ (1:U[k])) v w=1 :=
      ginibreRingRelativeUnitary_self (fun _ ↦ 1) v
    simp only [he',e,e']
    refine (norm_ginibreLocal_add_sub_add _ _ _ _).trans ?_
    refine (add_le_add (norm_ginibreLocal_add_sub_add _ _ _ _) le_rfl).trans ?_
    have h₁ := norm_ginibreLocal_if_sub_if (p:=i=j) _ _ (fun _ ↦
      (norm_ginibreLocal_add_sub_add _ _ _ _).trans
        (add_le_add (ht i (p i) (.inl c) (.inl f) (p i) (cyclicBlockDistance_finRotate_le i))
          (htf i (.inr c) (.inr f)))) (show 0≤(s+s)+s by positivity)
    have h₂ := norm_ginibreLocal_if_sub_if (p:=j=p i) _ _ (fun hEq ↦
      ht i j (.inl c) (.inr f) j (by rw [hEq]; exact cyclicBlockDistance_finRotate_le i))
      (show 0≤s+s by positivity)
    have h₃ := norm_ginibreLocal_if_sub_if (p:=j=p.symm i) _ _ (fun _ ↦ htf i (.inr c) (.inl f)) hs.le
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans (by unfold s; linarith)

theorem exists_ginibreRingGaugedAugmented_inverse_on_local_chart (k : ℕ) (hk : 0<k)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ d K : ℝ, 0<d ∧ 1≤K ∧ ∀ l : ℕ, ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (g h R : Fin (l+1) → M[k]) (u : Fin (l+1) → U[k]),
      (∀ i, ‖g i-1‖≤d) → (∀ i, ‖h i-1‖≤d) →
      (∀ i, ‖R i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤d) →
      (∀ i j, cyclicBlockDistance i j≤1 → ‖ginibreRingRelativeUnitary u i j-1‖≤d) →
      let T := ginibreRingGaugedAugmented g h R u a
      IsUnit T.det ∧ ‖T‖≤4 ∧ ‖T⁻¹‖≤2*K ∧
      ∀ i j, ‖T⁻¹ i j‖≤
        (1-((4*(2*K))^2)⁻¹)^((cyclicBlockDistance
          (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)-1)/2)*(4*(2*K)^2) := by
  obtain ⟨ε,K,hε,hK,hInv⟩ := exists_ginibreRingGaugedAugmented_inverse_of_entry_near k hk hδ
  obtain ⟨d,hd,hEntry⟩ := exists_ginibreRingGaugedAugmented_entry_near k hk hε
  refine ⟨d,K,hd,hK,?_⟩
  intro l a ha g h R u hg hh hR hU
  have ha' : ‖a‖≤1 := by nlinarith only [hδ,ha,norm_nonneg a]
  exact hInv l a ha g h R u (hEntry l a ha' g h R u hg hh hR hU)

end NHBandPoisson
