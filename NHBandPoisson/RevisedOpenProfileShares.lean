module

public import NHBandPoisson.RevisedOpenProfileTail

/-! Pass from increment concentration to the vertex shares. The bond
depth differs by at most one from the depth of either endpoint. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {δ θ T : ℝ} {y : Fin n → ℝ}

theorem share_difference {p q t : ℝ} (ht : 0≤t) (hp : p≤1) (hq : q≤1)
    (h : p≤Real.exp t*q) (h' : q≤Real.exp t*p) : |p-q|≤t := by
  have he (x z : ℝ) (hx : x≤1) (hh : x≤Real.exp t*z) (hx' : 0≤x) : x-z≤t := by
    have h₁ : Real.exp (-t)*x≤z := by
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact hh
    have ha := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) hx').trans h₁
    nlinarith
  by_cases h₀ : 0≤p
  · have h₁ : 0≤q := nonneg_of_mul_nonneg_right (h₀.trans h) (Real.exp_pos _)
    exact abs_sub_le_iff.mpr ⟨he _ _ hp h h₀,he _ _ hq h' h₁⟩
  have h₁ : 0≤q → False := fun hq ↦ h₀ (nonneg_of_mul_nonneg_right (hq.trans h') (Real.exp_pos _))
  have he' := Real.one_le_exp ht
  have h₂ : p≤q := h.trans (by nlinarith [not_le.mp h₁])
  have h₃ : q≤p := h'.trans (by nlinarith [not_le.mp h₀])
  rw [le_antisymm h₂ h₃,sub_self,abs_zero]
  exact ht

theorem share_unit (y : Fin n → ℝ) (i : Fin (n+1)) (j : Fin 3) :
    0≤openPathMaskedShare y i j ∧ openPathMaskedShare y i j≤1 := by
  have hp (a : Fin 3) : 0≤openPathMaskedShare y i a := maskedLocalShare_nonneg _ _ _ _
  exact ⟨hp _,(single_le_sum (fun b _ ↦ hp b) (mem_univ j)).trans_eq (sum_openPathMaskedShare y i)⟩

theorem interior_share (y : Fin n → ℝ) (i : Fin (n+1)) (j : Fin 3) (hi : 0<pathBondDepth i) :
    |openPathMaskedShare y i j-1/3| ≤
      2*(|openPathIncidentLog Fin.succ y i|+|openPathIncidentLog Fin.castSucc y i|) := by
  have he : openPathSlots i=univ := by
    unfold pathBondDepth at hi
    have h₁ : 0 < i.val := by omega
    have h₂ : i.val<n := by omega
    ext b
    rw [openPathSlots,mem_filter,and_iff_right (mem_univ _),iff_true_intro (mem_univ b),iff_true]
    fin_cases b <;> simp [h₁,h₂]
  have h₀ : maskedLocalShare (openPathSlots i) 0 0 j=1/3 := by
    simp [he,maskedLocalShare,maskedShareNumerator,shareNumerator]
  have hs : (openPathSlots i).Nonempty := ⟨1,one_mem_openPathSlots i⟩
  let u := openPathIncidentLog Fin.succ y i
  let v := openPathIncidentLog Fin.castSucc y i
  refine share_difference (by positivity) (share_unit y i j).2 (by norm_num) ?_ ?_
  · simpa only [openPathMaskedShare,u,v,sub_zero,h₀] using maskedLocalShare_le _ hs u v 0 0 j
  · simpa only [openPathMaskedShare,u,v,zero_sub,abs_neg,h₀] using maskedLocalShare_le _ hs 0 0 u v j

theorem incident_bound (hc : ProfileScale δ θ T) (hy : y∉badProfile W n θ T)
    (i : Fin (n+1)) (e : Fin n) (he : PathIncident i e) :
    |y e|≤2*envelope (columnEta W) θ T i := by
  have hu := le_of_not_gt (fun h ↦ hy ⟨e,h⟩)
  have hd : pathBondDepth i≤pathBondDepth e+1 := by
    unfold pathBondDepth
    rcases he with rfl|rfl <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
  have hθ : 0≤θ := by linarith [hc.half]
  have h₁ := pow_le_pow_of_le_one hθ hc.lt.le hd
  rw [pow_succ] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hc.half (pow_nonneg hθ (pathBondDepth e))
  have hη : 0≤columnEta W := Real.sqrt_nonneg _
  refine hu.trans ?_
  unfold envelope
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hc.one)

theorem good_share (hc : ProfileScale δ θ T) (hy : y∉badProfile W n θ T)
    (i : Fin (n+1)) (j : Fin 3) :
    |openPathMaskedShare y i j-1/3| ≤ envelope (columnEta W) θ (8*T) i := by
  have hθ : 0≤θ := by linarith [hc.half]
  have hT := zero_le_one.trans hc.one
  have hη : 0≤columnEta W := Real.sqrt_nonneg _
  by_cases hd : pathBondDepth i=0
  · obtain ⟨hp,hq⟩ := share_unit y i j
    rw [envelope,hd,pow_zero]
    exact abs_le.mpr ⟨by nlinarith [hc.one],by nlinarith [hc.one]⟩
  have hi := Nat.pos_of_ne_zero hd
  have hd' := hi
  unfold pathBondDepth at hd'
  obtain ⟨e,he⟩ : ∃ e : Fin n,i=e.succ :=
    ⟨⟨i.val-1,by omega⟩,Fin.ext (by simp;omega)⟩
  obtain ⟨g,hg⟩ : ∃ g : Fin n,i=g.castSucc := ⟨⟨i.val,by omega⟩,rfl⟩
  have h₁ : openPathIncidentLog Fin.succ y i=y e := by rw [he,openPathIncidentLog_succ]
  have h₂ : openPathIncidentLog Fin.castSucc y i=y g := by rw [hg,openPathIncidentLog_castSucc]
  refine (interior_share y i j hi).trans ?_
  rw [h₁,h₂,show envelope (columnEta W) θ (8*T) i=8*envelope (columnEta W) θ T i by
    unfold envelope;ring]
  linarith only [incident_bound hc hy i e (.inr he),incident_bound hc hy i g (.inl hg)]

end NHBandPoisson.RevisedOpen
