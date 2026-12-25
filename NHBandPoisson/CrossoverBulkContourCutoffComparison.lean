module

public import NHBandPoisson.CrossoverBulkContourFubini

/-! In the exterior of the retained domain every contour sector has a
positive or angular defect. In its interior the empty grid term cancels.
The two angular partitions can use different fixed thresholds. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 6000000 in
theorem enorm_integral_sub_le_contour_defect_masses
    {α β γ ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Fintype ι] [DecidableEq ι]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SFinite μ] [SFinite ν] [SFinite ρ]
    (positive : α→Finset ι) (angular : Bool→γ→Finset ι) (G : Finset ι→Finset ι)
    (hPositive : ∀ D,MeasurableSet {y | positive y=D})
    (hAngular : ∀ b D,MeasurableSet {Y | angular b Y=D})
    (C : Set (α×(β×γ))) (hC : MeasurableSet C)
    (hOuter : ∀ x∉C,positive x.1≠∅ ∨ angular false x.2.2≠∅)
    (hInner : ∀ x∈C,angular true x.2.2=∅)
    (raw : α×(β×γ)→ℂ) (hRaw : Measurable raw)
    (S : Finset ι→Finset ι→α×(β×γ)→ℂ) (hS : ∀ a r,Measurable (S a r))
    (hExpand : ∀ b x, raw x=∑ r∈(G (angular b x.2.2)).powerset,S (angular b x.2.2) r x)
    (c : ℝ≥0∞) (hc : c≠0) (m : Finset ι→Finset ι→Finset ι→ℝ≥0∞)
    (hFinite : ∀ p a r,m p a r≠⊤)
    (hMass : ∀ b p a r,r⊆G a →
      c*(∫⁻ y in {y | positive y=p},∫⁻ t,∫⁻ Y in {Y | angular b Y=a},
        ‖S a r (y,(t,Y))‖ₑ ∂ρ ∂ν ∂μ)≤m p a r) :
    let Ω := μ.prod (ν.prod ρ)
    Integrable raw Ω ∧ Integrable (C.indicator (S ∅ ∅)) Ω ∧
    c*‖(∫ x,raw x ∂Ω)-(∫ x,C.indicator (S ∅ ∅) x ∂Ω)‖ₑ ≤
      2*(∑ p,∑ a,∑ r,if p=∅ ∧ a=∅ ∧ r=∅ then 0 else m p a r) := by
  classical
  intro Ω
  let U (p : Finset ι) := {y | positive y=p}
  let V (b : Bool) (a : Finset ι) := {Y | angular b Y=a}
  let T (b : Bool) (p a : Finset ι) : Set (α×(β×γ)) := U p ×ˢ ((univ : Set β) ×ˢ V b a)
  let B (p a r : Finset ι) := ¬(p=∅ ∧ a=∅ ∧ r=∅)
  let F (p a r : Finset ι) := r⊆G a
  let I (p a r : Finset ι) := B p a r ∧ F p a r
  let L := ∑ p,∑ a,∑ r,if B p a r then m p a r else 0
  let base := ∑ p,∑ a,∑ r,m p a r
  let ret := C.indicator (S ∅ ∅)
  have hLocal (b : Bool) (A : Finset ι→Finset ι→Finset ι→Prop) [∀ p a r,Decidable (A p a r)]
      (x : α×(β×γ)) (K : Finset (Finset ι)) (hK : ∀ r∈K,A (positive x.1) (angular b x.2.2) r) :
      ‖∑ r∈K,S (angular b x.2.2) r x‖ₑ ≤
        ∑ p,∑ a,∑ r,if A p a r then (T b p a).indicator (fun z ↦ ‖S a r z‖ₑ) x else 0 := by
    let p₀ := positive x.1
    let a₀ := angular b x.2.2
    have hx : x∈T b p₀ a₀ := ⟨rfl,mem_univ _,rfl⟩
    let v (p a r : Finset ι) := if A p a r then (T b p a).indicator (fun z ↦ ‖S a r z‖ₑ) x else 0
    calc
      _ ≤ ∑ r∈K,‖S a₀ r x‖ₑ := enorm_sum_le _ _
      _ = ∑ r∈K,v p₀ a₀ r := Finset.sum_congr rfl fun r hr ↦ by
        have hh : A p₀ a₀ r := hK r hr
        simp only [v,ite_eq_left hh,indicator_of_mem hx]
      _ ≤ ∑ r,v p₀ a₀ r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ zero_le
      _ ≤ ∑ a,∑ r,v p₀ a r := Finset.single_le_sum (f:=fun a ↦ ∑ r,v p₀ a r) (fun _ _ ↦ zero_le) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f:=fun p ↦ ∑ a,∑ r,v p a r) (fun _ _ ↦ zero_le) (Finset.mem_univ _)
  have hApply (b : Bool) (A : Finset ι→Finset ι→Finset ι→Prop) [∀ p a r,Decidable (A p a r)]
      (hA : ∀ p a r,A p a r→F p a r) (f : α×(β×γ)→ℝ≥0∞)
      (hf : ∀ x,f x≤∑ p,∑ a,∑ r,if A p a r then
        (T b p a).indicator (fun z ↦ ‖S a r z‖ₑ) x else 0) :
      c*(∫⁻ x,f x ∂Ω) ≤ ∑ p,∑ a,∑ r,if A p a r then m p a r else 0 :=
    mul_lintegral_le_sum_sector_masses μ ν ρ U (V b) hPositive (hAngular b)
      A (fun _ a r z ↦ ‖S a r z‖ₑ) (fun _ a r ↦ (hS a r).enorm) f hf c m
      (fun p a r hr ↦ hMass b p a r (hA p a r hr))
  have hFull (b : Bool) : c*(∫⁻ x,‖raw x‖ₑ ∂Ω)≤base := by
    refine (hApply b F (fun _ _ _ h ↦ h) (fun x ↦ ‖raw x‖ₑ) ?_).trans ?_
    · intro x
      rw [hExpand b x]
      exact hLocal b F x _ (fun r hr ↦ Finset.mem_powerset.mp hr)
    · exact Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum fun r _ ↦ by split_ifs <;> simp
  have hRet : c*(∫⁻ x,‖ret x‖ₑ ∂Ω)≤base := by
    refine (hApply true F (fun _ _ _ h ↦ h) (fun x ↦ ‖ret x‖ₑ) ?_).trans ?_
    · intro x
      by_cases hx : x∈C
      · rw [show ret x=S ∅ ∅ x from indicator_of_mem hx _]
        have h := hLocal true F x {∅} (fun r hr ↦ by
          rw [Finset.mem_singleton.mp hr]
          exact Finset.empty_subset _)
        simpa only [Finset.sum_singleton,hInner x hx] using h
      · rw [show ret x=0 from indicator_of_notMem hx _,enorm_zero]
        exact zero_le
    · exact Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum fun r _ ↦ by split_ifs <;> simp
  have hBase : base≠⊤ := by
    unfold base
    exact ENNReal.sum_ne_top.mpr fun p _ ↦ ENNReal.sum_ne_top.mpr fun a _ ↦
      ENNReal.sum_ne_top.mpr fun r _ ↦ hFinite p a r
  have hIntegrable (f : α×(β×γ)→ℂ) (hf : Measurable f) (hb : c*(∫⁻ x,‖f x‖ₑ ∂Ω)≤base) :
      Integrable f Ω := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    apply lt_top_iff_ne_top.mpr
    intro h
    rw [h,ENNReal.mul_top hc] at hb
    exact hBase (top_le_iff.mp hb)
  have hi := hIntegrable raw hRaw (hFull false)
  have hj := hIntegrable ret ((hS ∅ ∅).indicator hC) hRet
  let out (x : α×(β×γ)) := Cᶜ.indicator (fun x ↦ ‖raw x‖ₑ) x
  let ins (x : α×(β×γ)) := C.indicator (fun x ↦ ‖raw x-ret x‖ₑ) x
  have hOut : c*(∫⁻ x,out x ∂Ω)≤L := by
    refine (hApply false I (fun _ _ _ h ↦ h.2) out ?_).trans ?_
    · intro x
      by_cases hx : x∈C
      · rw [show out x=0 from indicator_of_notMem (by simpa using hx) _]
        exact zero_le
      · rw [show out x=‖raw x‖ₑ from indicator_of_mem hx _,hExpand false x]
        exact hLocal false I x _ fun r hr ↦ ⟨fun h ↦ (hOuter x hx).elim
          (fun hh ↦ hh h.1) (fun hh ↦ hh h.2.1),Finset.mem_powerset.mp hr⟩
    · exact Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum fun r _ ↦ by by_cases h : B p a r <;> by_cases hh : F p a r <;> simp [I,h,hh]
  have hIn : c*(∫⁻ x,ins x ∂Ω)≤L := by
    refine (hApply true I (fun _ _ _ h ↦ h.2) ins ?_).trans ?_
    · intro x
      by_cases hx : x∈C
      · rw [show ins x=‖raw x-ret x‖ₑ from indicator_of_mem hx _,
          hExpand true x,show ret x=S ∅ ∅ x from indicator_of_mem hx _]
        have hSplit : (∑ r∈(G ∅).powerset,S ∅ r x)-S ∅ ∅ x =
            ∑ r∈(G ∅).powerset.erase ∅,S ∅ r x :=
          sub_eq_iff_eq_add.mpr (Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)).symm
        rw [hInner x hx,hSplit]
        have h := hLocal true I x ((G ∅).powerset.erase ∅) fun r hr ↦ by
          rw [hInner x hx]
          exact ⟨fun hh ↦ (Finset.mem_erase.mp hr).1 hh.2.2,
            Finset.mem_powerset.mp (Finset.mem_erase.mp hr).2⟩
        simpa only [hInner x hx] using h
      · rw [show ins x=0 from indicator_of_notMem hx _]
        exact zero_le
    · exact Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum fun r _ ↦ by by_cases h : B p a r <;> by_cases hh : F p a r <;> simp [I,h,hh]
  have hDiff (x : α×(β×γ)) : ‖raw x-ret x‖ₑ=out x+ins x := by
    by_cases hx : x∈C
    · simp [out,ins,indicator_of_mem hx,indicator_of_notMem (show x∉Cᶜ by simpa using hx)]
    · simp [out,ins,ret,indicator_of_notMem hx,indicator_of_mem (show x∈Cᶜ from hx)]
  refine ⟨hi,hj,?_⟩
  rw [← integral_sub hi hj]
  refine (mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)).trans ?_
  simp_rw [hDiff]
  rw [lintegral_add_left ((hRaw.enorm).indicator hC.compl),mul_add]
  have h := add_le_add hOut hIn
  rw [← two_mul] at h
  refine h.trans_eq ?_
  unfold L B
  simp only [ite_not]

end NHBandPoisson
