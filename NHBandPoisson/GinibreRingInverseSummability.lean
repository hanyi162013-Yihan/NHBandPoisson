module

public import NHBandPoisson.CyclicBlockGeometry
public import NHBandPoisson.GinibreBandedInverse

/-! Cyclic geometric decay is summable with bounds independent
of the ring length and proportional only to the number of internal labels. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Fin.CommRing

namespace NHBandPoisson

private theorem sum_pow_le_geometric_of_injective {I : Type*} [Fintype I]
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (f : I → ℕ) (hf : Function.Injective f) :
    (∑ i : I, r^(f i)) ≤ (1-r)⁻¹ := by
  classical
  calc
    _ = ∑ n ∈ (Finset.univ : Finset I).image f, r^n :=
      (Finset.sum_image (fun _ _ _ _ h ↦ hf h)).symm
    _ ≤ ∑' n : ℕ, r^n := (summable_geometric_of_lt_one hr₀ hr).sum_le_tsum _ fun n _ ↦ pow_nonneg hr₀ n
    _ = _ := tsum_geometric_of_lt_one hr₀ hr

variable {L : ℕ} [NeZero L]
local notation "J" => Fin L

theorem sum_pow_cyclicBlockDistance_le (j : J) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) :
    (∑ i : J, r^(cyclicBlockDistance j i)) ≤ 2*(1-r)⁻¹ := by
  let f (i : J) := ((ZMod.finEquiv L) (i-j)).val
  have hf : Function.Injective f := fun a b h ↦ sub_left_inj.mp ((ZMod.finEquiv L).injective (ZMod.val_injective L h))
  have hfi (i : J) : f i < L := ZMod.val_lt _
  have hg : Function.Injective (fun i : J ↦ L-f i) := by
    intro a b h
    change L-f a=L-f b at h
    apply hf
    have ha := hfi a
    have hb := hfi b
    omega
  have he (i : J) : cyclicBlockDistance j i = min (f i) (L-f i) := by
    unfold cyclicBlockDistance
    rw [ZMod.valMinAbs_natAbs_eq_min]
  calc
    _ ≤ ∑ i : J, (r^(f i)+r^(L-f i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [he]
      rcases le_total (f i) (L-f i) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg hr₀ _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg hr₀ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,two_mul]
      exact add_le_add (sum_pow_le_geometric_of_injective hr₀ hr f hf)
        (sum_pow_le_geometric_of_injective hr₀ hr _ hg)

variable {F : Type*} [Fintype F]
local notation "I" => J × F
local notation "M" => Matrix I I ℂ

theorem sum_norm_cyclicMatrix_of_geometric_le (A : M) {r C : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hC : 0 ≤ C) (h : ∀ i j : I, ‖A i j‖ ≤ C*r^(cyclicBlockDistance i.1 j.1)) :
    (∀ j : I, (∑ i : I, ‖A i j‖) ≤ 2*(Fintype.card F:ℝ)*C*(1-r)⁻¹) ∧
      ∀ i : I, (∑ j : I, ‖A i j‖) ≤ 2*(Fintype.card F:ℝ)*C*(1-r)⁻¹ := by
  have hs (i : J) : (∑ j : I, C*r^(cyclicBlockDistance i j.1)) ≤
      2*(Fintype.card F:ℝ)*C*(1-r)⁻¹ := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le i hr₀ hr)
      (mul_nonneg (by positivity) hC)).trans_eq ?_
    ring
  constructor
  · intro j
    refine (Finset.sum_le_sum (fun i _ ↦ ?_)).trans (hs j.1)
    rw [cyclicBlockDistance_comm j.1 i.1]
    exact h i j
  · intro i
    exact (Finset.sum_le_sum (fun j _ ↦ h i j)).trans (hs i.1)

variable [DecidableEq F]

theorem exists_norm_entry_ginibreRingBandedNeumannInverse_mul_geometric {r s : ℕ} (T B : M)
    (hT : ginibreBandedWithin (fun i j : I ↦ cyclicBlockDistance i.1 j.1) r T)
    (hB : ginibreBandedWithin (fun i j : I ↦ cyclicBlockDistance i.1 j.1) s B)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) (hOp : ‖T‖ ≤ ρ) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ ∀ i j : I,
      ‖(((1:M)-T)⁻¹*B) i j‖ ≤
        (ρ⁻¹*(1-ρ)⁻¹*‖B‖)*v^(cyclicBlockDistance i.1 j.1) := by
  let u := r+s+1
  have hu : 0 < u := by unfold u; omega
  have huR : (0:ℝ) < u := by positivity
  let v := Real.exp (Real.log ρ/(u:ℝ))
  have hv₀ : 0 < v := Real.exp_pos _
  have hv : v < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (Real.log_neg hρ₀ hρ) huR)
  have hp : v^u=ρ := by
    unfold v
    rw [← Real.exp_nat_mul]
    rw [show (u:ℝ)*(Real.log ρ/(u:ℝ))=Real.log ρ from by field_simp [huR.ne']]
    exact Real.exp_log hρ₀
  refine ⟨v,hv₀,hv,?_⟩
  intro i j
  let d := cyclicBlockDistance i.1 j.1
  let k := d/u
  have hCut (m : ℕ) (hm : m < k) : m*r+s < d := by
    have h₁ : (m+1)*u ≤ d := (Nat.le_div_iff_mul_le hu).mp hm
    have h₂ : m*r ≤ m*u := Nat.mul_le_mul_left _ (by unfold u; omega)
    rw [Nat.add_mul,one_mul] at h₁
    have h₃ : s < u := by unfold u; omega
    omega
  have hDist : d ≤ u*k+u := by
    have ha := Nat.mod_add_div d u
    have hb := Nat.mod_lt d hu
    change d % u+u*k=d at ha
    omega
  have hpk : ρ^k ≤ ρ⁻¹*v^d := by
    have h := pow_le_pow_of_le_one hv₀.le hv.le hDist
    rw [pow_add,pow_mul,hp] at h
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hρ₀).mpr h
  have h := norm_entry_ginibreBandedNeumannInverse_mul_le
    (fun a : I ↦ cyclicBlockDistance_self a.1)
    (fun a b c : I ↦ cyclicBlockDistance_triangle a.1 b.1 c.1)
    hT hB hρ hOp i j k hCut
  refine h.trans ?_
  calc
    _ ≤ (ρ⁻¹*v^d)*(1-ρ)⁻¹*‖B‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpk (inv_nonneg.mpr (sub_pos.mpr hρ).le))
        (norm_nonneg _)
    _ = _ := by ring

end NHBandPoisson
