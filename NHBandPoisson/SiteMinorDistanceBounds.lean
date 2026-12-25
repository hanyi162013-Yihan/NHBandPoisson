module

public import NHBandPoisson.SiteMinorBoundaryMoments

/-! Distances and the two possible neighbors of the shortened block. -/

@[expose] public section

open scoped Matrix ENNReal Fin.IntCast Fin.NatCast Fin.CommRing BigOperators

namespace NHBandPoisson

variable {ℓ : ℕ}

theorem openBlockDistance_triangle (a b c : Fin ℓ) :
    openBlockDistance a c ≤ openBlockDistance a b + openBlockDistance b c := by
  unfold openBlockDistance
  omega

theorem openBlockDistance_self (a : Fin ℓ) : openBlockDistance a a = 0 := by
  simp [openBlockDistance]

theorem openBlockDistance_le_one_of_adjacent {a b : Fin ℓ} (h : OpenAdjacent a b) :
    openBlockDistance a b ≤ 1 := by
  rcases h with rfl | h | h
  · simp [openBlockDistance]
  · unfold openBlockDistance
    omega
  · unfold openBlockDistance
    omega

theorem cyclicBlockDistance_le_one_of_adjacent [NeZero ℓ] {a b : Fin ℓ} (h : Adjacent a b) :
    cyclicBlockDistance a b ≤ 1 := by
  rcases (adjacent_iff_add_one a b).mp h with rfl | h | h
  · simp only [cyclicBlockDistance_self,zero_le]
  · exact (cyclicBlockDistance_le_natAbs_of_shift a b 1 (by simpa using h)).trans (by decide)
  · rw [cyclicBlockDistance_comm]
    exact (cyclicBlockDistance_le_natAbs_of_shift b a 1 (by simpa using h)).trans (by decide)

theorem card_open_minorBlockNeighbors_le_two (a : Fin ℓ) :
    (minorBlockNeighbors OpenAdjacent a).card ≤ 2 := by
  let e : DeletedBlock a ↪ ℕ := ⟨fun b ↦ b.val.val,fun _ _ h ↦ Subtype.ext (Fin.ext h)⟩
  let S := minorBlockNeighbors OpenAdjacent a
  have h : S.map e ⊆ {a.val-1,a.val+1} := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    have hAdj := (Finset.mem_filter.mp hb).2
    rcases hAdj with hEq | h | h
    · exact (b.property hEq.symm).elim
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by exact h.symm)))
    · exact Finset.mem_insert.mpr (Or.inl (by change b.val.val=a.val-1; omega))
  calc
    S.card = (S.map e).card := (Finset.card_map e).symm
    _ ≤ ({a.val-1,a.val+1} : Finset ℕ).card := Finset.card_le_card h
    _ ≤ 2 := by simp

theorem card_ring_minorBlockNeighbors_le_two [NeZero ℓ] (a : Fin ℓ) :
    (minorBlockNeighbors Adjacent a).card ≤ 2 := by
  let e : DeletedBlock a ↪ Fin ℓ := Function.Embedding.subtype _
  let S := minorBlockNeighbors Adjacent a
  have h : S.map e ⊆ {a-1,a+1} := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    have hAdj := (adjacent_iff_add_one a b.val).mp (Finset.mem_filter.mp hb).2
    rcases hAdj with hEq | h | h
    · exact (b.property hEq.symm).elim
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm))
    · exact Finset.mem_insert.mpr (Or.inl ((eq_sub_iff_add_eq).mpr h))
  calc
    S.card = (S.map e).card := (Finset.card_map e).symm
    _ ≤ ({a-1,a+1} : Finset (Fin ℓ)).card := Finset.card_le_card h
    _ ≤ 2 := by simpa using (Finset.card_insert_le (a-1) ({a+1} : Finset (Fin ℓ)))

theorem exp_decay_le_of_distance_le_add_one {W D d : ℕ} (hW : 0<W)
    {c : ℝ} (hc : 0≤c) (hd : D≤d+1) :
    Real.exp (-c*d/W) ≤ Real.exp c * Real.exp (-c*D/W) := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd' : (D : ℝ) ≤ (d : ℝ)+1 := by exact_mod_cast hd
  have hNum : -c*(d : ℝ)+c*D≤c*(W:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hd' hc,mul_le_mul_of_nonneg_left hw hc]
  have hDiv := (div_le_iff₀ (by positivity : (0:ℝ)<W)).mpr hNum
  rw [add_div] at hDiv
  rw [show -c*(D:ℝ)/W= -(c*D/W) by rw [neg_mul,neg_div]]
  linarith

theorem sum_neighborGreenEnvelope_le {I : Type*} {W D : ℕ} (hW : 0 < W) (s : Finset I)
    (hs : s.card ≤ 2) (d : I → ℕ) (hd : ∀ u ∈ s, D ≤ d u + 1)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) :
    (∑ u ∈ s, ENNReal.ofReal (2*(W : ℝ)) * blockMomentEnvelope W C c (d u)) ≤
      ENNReal.ofReal ((4*C*Real.exp c) * (W : ℝ)^18 * Real.exp (-c*D/W)) := by
  let B := 2*C*Real.exp c*(W : ℝ)^18*Real.exp (-c*D/W)
  have hB : 0 ≤ B := by unfold B; positivity
  have hTerm (u : I) (hu : u ∈ s) :
      ENNReal.ofReal (2*(W : ℝ)) * blockMomentEnvelope W C c (d u) ≤ ENNReal.ofReal B := by
    unfold blockMomentEnvelope
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he := exp_decay_le_of_distance_le_add_one hW hc (hd u hu)
    calc
      _ ≤ (2*(W:ℝ))*(C*(W:ℝ)^17*(Real.exp c * Real.exp (-c*D/W))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
      _ = B := by unfold B; ring
  calc
    _ ≤ ∑ _u ∈ s, ENNReal.ofReal B := Finset.sum_le_sum hTerm
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal B := by simp
    _ ≤ 2 * ENNReal.ofReal B := mul_le_mul_left (by exact_mod_cast hs) _
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      congr 1
      unfold B
      ring

end NHBandPoisson
