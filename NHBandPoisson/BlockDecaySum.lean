module

public import NHBandPoisson.RingSpatialDecay
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Summing an exponential decay in block distance costs at most the
smaller of the box length and a constant times the block width. -/

@[expose] public section

open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {ℓ : ℕ}

theorem card_cyclicBlockSphere_le_two [NeZero ℓ] (a : Fin ℓ) (r : ℕ) :
    (Finset.univ.filter (fun b ↦ cyclicBlockDistance a b=r)).card≤2 := by
  let u := a+((r : ℤ) : Fin ℓ)
  let v := a+((-(r : ℤ)) : Fin ℓ)
  have hs : Finset.univ.filter (fun b ↦ cyclicBlockDistance a b=r) ⊆ {u,v} := by
    intro b hb
    have hd := (Finset.mem_filter.mp hb).2
    have hBall : b∈cyclicBlockBall a r := mem_cyclicBlockBall.mpr hd.le
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hBall
    have htr := Finset.mem_Icc.mp ht
    have h1 : t.natAbs≤r := by omega
    have h2 : r≤t.natAbs := hd ▸ cyclicBlockDistance_le_natAbs_of_shift a b t he
    have hh : t.natAbs=r := le_antisymm h1 h2
    rcases Int.natAbs_eq_iff.mp hh with h | h
    · exact Finset.mem_insert.mpr (Or.inl (by rw [← he,h]))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [← he,h]; simp [v])))
  exact (Finset.card_le_card hs).trans (by simpa using Finset.card_insert_le u ({v} : Finset (Fin ℓ)))

theorem card_openBlockSphere_le_two (a : Fin ℓ) (r : ℕ) :
    (Finset.univ.filter (fun b ↦ openBlockDistance a b=r)).card≤2 := by
  classical
  let f (b : Fin ℓ) := decide (a.val≤b.val)
  have hf : Set.InjOn f {b | openBlockDistance a b=r} := by
    intro b hb c hc he
    change openBlockDistance a b=r at hb
    change openBlockDistance a c=r at hc
    unfold openBlockDistance at hb hc
    apply Fin.ext
    have he' : a.val≤b.val ↔ a.val≤c.val := by
      unfold f at he
      exact decide_eq_decide.mp he
    by_cases h : a.val≤b.val
    · have h' := he'.mp h
      omega
    · have h' := mt he'.mpr h
      omega
  have hI : (Finset.univ.filter (fun b ↦ openBlockDistance a b=r)).card =
      ((Finset.univ.filter (fun b ↦ openBlockDistance a b=r)).image f).card := by
    symm
    apply Finset.card_image_of_injOn
    intro b hb c hc
    exact hf (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
  rw [hI]
  exact (Finset.card_le_univ _).trans_eq (by decide : Fintype.card Bool=2)

theorem sum_decay_of_small_spheres {I : Type*} [Fintype I] (d : I → ℕ) (N : ℕ)
    (hd : ∀ i, d i<N) (hSphere : ∀ r, (Finset.univ.filter (fun i ↦ d i=r)).card≤2)
    {t : ℝ} (ht : 0<t) :
    (∑ i, Real.exp (-t*(d i : ℝ)))≤min (Fintype.card I : ℝ) (2*(1+t⁻¹)) := by
  classical
  apply le_min
  · calc
      _ ≤ ∑ _ : I, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (by positivity))
      _ = _ := by simp
  · let f (r : ℕ) := Real.exp (-t*(r : ℝ))
    have hMap : ∀ i∈(Finset.univ : Finset I), d i∈Finset.range N :=
      fun i _ ↦ Finset.mem_range.mpr (hd i)
    have hFib (r : ℕ) : (∑ i ∈ Finset.univ.filter (fun i ↦ d i=r), f (d i)) ≤ 2*f r := by
      calc
        _ = ∑ _i ∈ (Finset.univ.filter (fun i ↦ d i=r)), f r := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = ((Finset.univ.filter (fun i ↦ d i=r)).card : ℝ)*f r := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hSphere r) (by unfold f; positivity)
    have hq : Real.exp (-t)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hDen : 0<1-Real.exp (-t) := sub_pos.mpr hq
    have htExp : t≤Real.exp t-1 := by
      linarith [Real.add_one_le_exp t]
    have hExp1 : 0<Real.exp t-1 := ht.trans_le htExp
    have hInv : (1-Real.exp (-t))⁻¹≤1+t⁻¹ := by
      have he : (1-Real.exp (-t))⁻¹=1+(Real.exp t-1)⁻¹ := by
        rw [Real.exp_neg]
        have h : 1-(Real.exp t)⁻¹=(Real.exp t-1)/(Real.exp t) := by
          field_simp [(Real.exp_pos t).ne']
        rw [h,inv_div]
        field_simp [hExp1.ne']
        ring
      rw [he]
      exact add_le_add le_rfl (inv_anti₀ ht htExp)
    calc
      _ = ∑ r ∈ Finset.range N, ∑ i ∈ Finset.univ.filter (fun i ↦ d i=r), f (d i) :=
        (Finset.sum_fiberwise_of_maps_to hMap (fun i ↦ f (d i))).symm
      _ ≤ ∑ r ∈ Finset.range N, (2*f r) := Finset.sum_le_sum fun r _ ↦ hFib r
      _ = 2*∑ r ∈ Finset.range N, Real.exp (-t)^r := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        dsimp [f]
        rw [← Real.exp_nat_mul,show (r : ℝ)*(-t)=(-t)*(r : ℝ) from mul_comm ..]
      _ ≤ 2*(1-Real.exp (-t))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h := hasSum_geometric_of_lt_one (Real.exp_nonneg (-t)) hq
        exact h.tsum_eq ▸ h.summable.sum_le_tsum (Finset.range N) (fun n _ ↦ by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by norm_num)

theorem sum_cyclicBlockDecay_le [NeZero ℓ] (a : Fin ℓ) {t : ℝ} (ht : 0<t) :
    (∑ b : Fin ℓ, Real.exp (-t*(cyclicBlockDistance a b : ℝ)))≤
      min (ℓ : ℝ) (2*(1+t⁻¹)) := by
  have h b : cyclicBlockDistance a b<ℓ := by
    have h := cyclicBlockDistance_le_half a b
    have := a.isLt
    omega
  simpa using sum_decay_of_small_spheres (cyclicBlockDistance a) ℓ h (card_cyclicBlockSphere_le_two a) ht

theorem sum_openBlockDecay_le (a : Fin ℓ) {t : ℝ} (ht : 0<t) :
    (∑ b : Fin ℓ, Real.exp (-t*(openBlockDistance a b : ℝ)))≤
      min (ℓ : ℝ) (2*(1+t⁻¹)) := by
  have h (b : Fin ℓ) : openBlockDistance a b<ℓ := by
    unfold openBlockDistance
    have := a.isLt
    have := b.isLt
    omega
  simpa using sum_decay_of_small_spheres (openBlockDistance a) ℓ h (card_openBlockSphere_le_two a) ht

end NHBandPoisson
