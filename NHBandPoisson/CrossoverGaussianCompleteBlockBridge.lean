module

public import NHBandPoisson.CrossoverGaussianBlockGrid
public import NHBandPoisson.WeightedGaussianSums
public import NHBandPoisson.CrossoverWickBlockLinear

/-! Reading the independent Gaussian bridge on complete
innovation blocks changes each fixed-time coordinate by
a uniformly small mean-square error. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverCompleteBlockBridgeWeight (L d : ℕ) (t : unitInterval) (i : Fin L) : ℝ :=
  (if i.val<d*crossoverBlockGridIndex L d t then 1 else 0)-
    (t:ℝ)*(if i.val<d*(L/d) then 1 else 0)

def crossoverCompleteBlockBridgeEval (L d : ℕ) (t : unitInterval) (x : Fin L → ℝ) : ℝ :=
  (Real.sqrt L)⁻¹*(∑ i, crossoverCompleteBlockBridgeWeight L d t i*x i)

theorem sum_sq_crossoverCompleteBlockBridgeWeight_error_le
    {L d : ℕ} (hd : 0<d) (t : unitInterval) :
    (∑ i : Fin L, (quadraticRingCenteredPrefixWeight L (t:ℝ) i-
      crossoverCompleteBlockBridgeWeight L d t i)^2)≤2*(d:ℝ) := by
  let a := d*crossoverBlockGridIndex L d t
  let b := d*(L/d)
  let U := (Finset.univ : Finset (Fin L)).filter (fun i ↦ a ≤ i.val ∧ i.val<a+d)
  let V := (Finset.univ : Finset (Fin L)).filter (fun i ↦ b ≤ i.val)
  let P := quadraticRingPrefixWeight L (t:ℝ)
  let R (i : Fin L) := P i-(if i.val<a then (1:ℝ) else 0)
  let T (i : Fin L) := (t:ℝ)*(if i.val<b then (0:ℝ) else 1)
  let D (i : Fin L) := quadraticRingCenteredPrefixWeight L (t:ℝ) i-
    crossoverCompleteBlockBridgeWeight L d t i
  have ha := crossoverBlockGridIndex_bounds L hd t
  change (a:ℝ)≤(L:ℝ)*(t:ℝ) ∧ (L:ℝ)*(t:ℝ)<(a:ℝ)+(d:ℝ) at ha
  have hb₀ := (crossoverBlockGridIndex_bounds L hd (1:unitInterval)).2
  rw [crossoverBlockGridIndex_one] at hb₀
  have hb : L<b+d := by
    change (L:ℝ)*1<((b:ℕ):ℝ)+(d:ℝ) at hb₀
    rw [mul_one,← Nat.cast_add] at hb₀
    exact_mod_cast hb₀
  have hD (i : Fin L) : D i=R i-T i := by
    by_cases hi : i.val<b
    · simp [D,quadraticRingCenteredPrefixWeight,crossoverCompleteBlockBridgeWeight,P,R,T,hi,b,a]
    · simp [D,quadraticRingCenteredPrefixWeight,crossoverCompleteBlockBridgeWeight,P,R,T,hi,b,a]
      ring
  have hR₁ (i : Fin L) (hi : i.val<a) : P i=1 := by
    have hI : (i.val:ℝ)+1≤(a:ℝ) := by exact_mod_cast hi
    have h : 1≤(L:ℝ)*(t:ℝ)-(i.val:ℝ) := by linarith only [hI,ha.1]
    unfold P quadraticRingPrefixWeight
    rw [max_eq_right (zero_le_one.trans h),min_eq_left h]
  have hR₀ (i : Fin L) (hi : a+d ≤ i.val) : P i=0 := by
    have hI : (a:ℝ)+(d:ℝ)≤(i.val:ℝ) := by exact_mod_cast hi
    have h : (L:ℝ)*(t:ℝ)-(i.val:ℝ)≤0 := by linarith only [hI,ha.2]
    unfold P quadraticRingPrefixWeight
    rw [max_eq_left h,min_eq_right zero_le_one]
  have hR (i : Fin L) : 0≤R i ∧ R i≤1 := by
    by_cases hi : i.val<a
    · simp [R,hi,hR₁ i hi]
    · simpa only [R,ite_eq_right hi,sub_zero] using
        And.intro (quadraticRingPrefixWeight_nonneg L (t:ℝ) i) (quadraticRingPrefixWeight_le_one L (t:ℝ) i)
  have hT (i : Fin L) : 0≤T i ∧ T i≤1 := by
    by_cases hi : i.val<b
    · simp [T,hi]
    · unfold T
      rw [ite_eq_right hi,mul_one]
      exact ⟨t.property.1,t.property.2⟩
  have hOne (i : Fin L) : (D i)^2≤1 := by
    rw [hD]
    have hv : |R i-T i|≤1 :=
      abs_le.mpr ⟨by linarith only [(hR i).1,(hT i).2],by linarith only [(hR i).2,(hT i).1]⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hz (i : Fin L) (hi : i∉U ∪ V) : D i=0 := by
    have hU : i∉U := fun h ↦ hi (Finset.mem_union.mpr (Or.inl h))
    have hV : i∉V := fun h ↦ hi (Finset.mem_union.mpr (Or.inr h))
    have hy : i.val<b := by simpa [V,not_le] using hV
    have hT₀ : T i=0 := by simp [T,hy]
    rw [hD,hT₀,sub_zero]
    by_cases hx : i.val<a
    · simp [R,hx,hR₁ i hx]
    · have hw : a+d ≤ i.val := by
        have h := fun h' : i.val<a+d ↦ hU (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hx,h'⟩)
        exact le_of_not_gt h
      simp [R,hx,hR₀ i hw]
  have hUcard : U.card≤d := by
    have h := Finset.card_le_card_of_injOn (s:=U) (t:=Finset.Ico a (a+d)) (Fin.val : Fin L → ℕ)
      (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using h
  have hVcard : V.card≤d := by
    have h := Finset.card_le_card_of_injOn (s:=V) (t:=Finset.Ico b (b+d)) (Fin.val : Fin L → ℕ)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2,i.isLt.trans hb⟩) Fin.val_injective.injOn
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using h
  change (∑ i, (D i)^2)≤_
  rw [← Finset.sum_subset (Finset.subset_univ (U∪V)) (fun i _ hi ↦ by rw [hz i hi,zero_pow (by decide : (2:ℕ)≠0)])]
  calc
    _ ≤ ∑ _ ∈ U∪V, (1:ℝ) := Finset.sum_le_sum fun i _ ↦ hOne i
    _ = ((U∪V).card:ℝ) := by simp
    _ ≤ (d+d:ℕ) := by
      exact_mod_cast (Finset.card_union_le U V).trans (add_le_add hUcard hVcard)
    _ = _ := by push_cast; ring

theorem integrable_and_integral_sq_ringIidGaussianPathSample_sub_completeBlockBridgeEval_le
    (l : ℕ) {d : ℕ} (hd : 0<d) (t : unitInterval) :
    let f (x : Fin (l+1) → ℝ) :=
      (ringIidGaussianPathSample l x t-crossoverCompleteBlockBridgeEval (l+1) d t x)^2
    Integrable f (crossoverGaussianBlockLaw (l+1)) ∧
      (∫ x, f x ∂crossoverGaussianBlockLaw (l+1))≤2*(d:ℝ)/((l+1:ℕ):ℝ) := by
  intro f
  let L := l+1
  let u (i : Fin L) := quadraticRingCenteredPrefixWeight L (t:ℝ) i-
    crossoverCompleteBlockBridgeWeight L d t i
  let w (i : Fin L) := (Real.sqrt L)⁻¹*u i
  let μ := gaussianReal 0 1
  let ν := crossoverGaussianBlockLaw L
  let F := weightedProductSum w (id : ℝ → ℝ)
  have hF (x : Fin L → ℝ) :
      ringIidGaussianPathSample l x t-crossoverCompleteBlockBridgeEval L d t x=F x := by
    unfold F weightedProductSum w u crossoverCompleteBlockBridgeEval ringIidGaussianPathSample
    rw [quadraticRingInterpolatedPath_apply,← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _*(x i*quadraticRingCenteredPrefixWeight L (t:ℝ) i-
      crossoverCompleteBlockBridgeWeight L d t i*x i)=_
    simp only [id_eq]
    ring
  have hStd : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_gaussianReal 2
  have hM : (∫ x, F x ∂ν)=0 := by
    have h := integral_weightedProductSum μ w hStd
    rw [show (∫ x : ℝ, id x ∂μ)=0 from integral_id_gaussianReal,mul_zero] at h
    exact h
  have hVar : variance F ν=∑ i, (w i)^2 := by
    have h := variance_weightedProductSum μ w hStd
    rw [show variance (id : ℝ → ℝ) μ=1 from variance_id_gaussianReal,mul_one] at h
    exact h
  have hI : MemLp F 2 ν := memLp_weightedProductSum_two μ w hStd
  refine ⟨?_,?_⟩
  · change Integrable (fun x : Fin L → ℝ ↦
      (ringIidGaussianPathSample l x t-crossoverCompleteBlockBridgeEval L d t x)^2) ν
    simp_rw [hF]
    exact (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mp hI
  rw [variance_eq_sub hI,hM,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hVar
  change (∫ x : Fin L → ℝ, (ringIidGaussianPathSample l x t-
    crossoverCompleteBlockBridgeEval L d t x)^2 ∂ν)≤_
  simp_rw [hF]
  change (∫ x, (F x)^2 ∂ν)=_ at hVar
  rw [hVar]
  have hL : 0<(L:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos l)
  unfold w
  simp only [mul_pow,inv_pow,Real.sq_sqrt hL.le,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_sq_crossoverCompleteBlockBridgeWeight_error_le (L:=L) hd t)
    (inv_nonneg.mpr hL.le)).trans_eq (by rw [div_eq_mul_inv,mul_comm])

theorem sum_crossoverGaussianBlock_linear_unit (d k : ℕ) (x : ℕ → ℝ) :
    (∑ j ∈ Finset.range k, crossoverGaussianLinearScore (fun _ : Fin d ↦ 1) (crossoverGaussianBlock d x j)) =
      ∑ j ∈ Finset.range (d*k),x j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.mul_succ,Finset.sum_range_add]
    congr 1
    simp only [crossoverGaussianLinearScore,crossoverGaussianBlock,one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ x (k*d+j)),Nat.mul_comm k d]

theorem crossoverCompleteBlockBridgeEval_eq_block_sums (L : ℕ) {d : ℕ} (hd : 0<d)
    (t : unitInterval) (x : ℕ → ℝ) :
    let g (j : ℕ) := crossoverGaussianLinearScore (fun _ : Fin d ↦ 1) (crossoverGaussianBlock d x j)
    crossoverCompleteBlockBridgeEval L d t (crossoverFiniteInnovations L x)=
      (Real.sqrt L)⁻¹*((∑ j ∈ Finset.range (crossoverBlockGridIndex L d t),g j)-
        (t:ℝ)*(∑ j ∈ Finset.range (L/d),g j)) := by
  intro g
  let a := d*crossoverBlockGridIndex L d t
  let b := d*(L/d)
  have ha : a≤L := by
    have h₁ : (a:ℝ)≤(L:ℝ)*(t:ℝ) := (crossoverBlockGridIndex_bounds L hd t).1
    have h₂ : (L:ℝ)*(t:ℝ)≤L := (mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _)).trans_eq (mul_one _)
    exact_mod_cast h₁.trans h₂
  have hb : b≤L := by
    unfold b
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self L d
  have hPrefix (m : ℕ) (hm : m≤L) :
      (∑ i : Fin L, if i.val<m then x i.val else 0)=∑ i ∈ Finset.range m,x i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i<m then x i else 0),← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hi ↦ ⟨hi.trans_le hm,hi⟩⟩
  have hs (m : ℕ) (i : Fin L) :
      (if i.val<m then (1:ℝ) else 0)*x i.val=if i.val<m then x i.val else 0 := by
    split_ifs <;> simp
  unfold crossoverCompleteBlockBridgeEval crossoverCompleteBlockBridgeWeight crossoverFiniteInnovations
  change (Real.sqrt L)⁻¹*(∑ i : Fin L, ((if i.val<a then 1 else 0)-
    (t:ℝ)*(if i.val<b then 1 else 0))*x i.val)=_
  simp_rw [sub_mul,mul_assoc (t:ℝ),hs,Finset.sum_sub_distrib,← Finset.mul_sum,hPrefix a ha,hPrefix b hb]
  unfold g
  rw [sum_crossoverGaussianBlock_linear_unit,sum_crossoverGaussianBlock_linear_unit]

end NHBandPoisson
