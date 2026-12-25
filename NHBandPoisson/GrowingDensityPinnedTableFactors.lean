module

public import NHBandPoisson.GrowingDensityTableBadBuffer
public import NHBandPoisson.KernelReferenceTableEnvelope

/-! The fixed-sign table weight at an arbitrary pin uses the same
masked row minors as the endpoint law. The owner of each marked edge
column is the endpoint farther from the pin. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def growingDensityPinnedColumnOwner (r : Fin (n+1)) (e : Fin n) : Fin (n+1) :=
  if e.val < r.val then e.castSucc else e.succ

theorem growingDensityPinnedColumnOwner_incident (r : Fin (n+1)) (e : Fin n) :
    PathIncident (growingDensityPinnedColumnOwner r e) e := by
  unfold growingDensityPinnedColumnOwner
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem growingDensityPinnedColumnOwner_ne_pin (r : Fin (n+1)) (e : Fin n) :
    growingDensityPinnedColumnOwner r e ≠ r := by
  unfold growingDensityPinnedColumnOwner
  split <;> intro h <;> have hh := congrArg Fin.val h <;> simp at hh <;> omega

theorem growingDensityPinnedColumnOwner_injective (r : Fin (n+1)) :
    Function.Injective (growingDensityPinnedColumnOwner r) := by
  intro e f h
  have hval := congrArg Fin.val h
  unfold growingDensityPinnedColumnOwner at hval
  split_ifs at hval <;> simp only [Fin.val_castSucc,Fin.val_succ] at hval <;>
    apply Fin.ext <;> omega

theorem exists_growingDensityPinnedColumnOwner (r b : Fin (n+1)) (hb : b≠r) :
    ∃ e : Fin n, growingDensityPinnedColumnOwner r e=b := by
  by_cases h : b.val < r.val
  · let e : Fin n := ⟨b.val,by have := r.isLt; omega⟩
    have he : e.val < r.val := h
    refine ⟨e,?_⟩
    rw [growingDensityPinnedColumnOwner,ite_eq_left he]
    exact Fin.ext rfl
  · have hbr : r.val < b.val := by
      have hne := fun he : b.val=r.val ↦ hb (Fin.ext he)
      omega
    let e : Fin n := ⟨b.val-1,by have := b.isLt; omega⟩
    have he : ¬e.val < r.val := by dsimp only [e]; omega
    refine ⟨e,?_⟩
    rw [growingDensityPinnedColumnOwner,ite_eq_right he]
    apply Fin.ext
    simp only [Fin.val_succ,e]
    omega

def growingDensityPinnedReferenceBeta (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (A : Fin (n+1) → ℕ) (i : Fin (n+1)) : ℝ :=
  if i=r ∧ transverse=false then 0 else 3*(W:ℝ)/(A i:ℝ)

def growingDensityPinnedReferenceBranchFactor (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (A : Fin (n+1) → ℕ) : ℝ := if transverse then (A r:ℝ)/((W-1:ℕ):ℝ) else 1

def growingDensityPinnedFixedSignRowFactor (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (A : Fin (n+1) → ℕ) (q : ℝ) (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n)
    (i : Fin (n+1)) : ℝ :=
  maskedReferenceLocalMinor (openPathSlots i) (openPathIncidentLog Fin.succ y i)
    (openPathIncidentLog Fin.castSucc y i) (growingDensityPinnedReferenceBeta W r transverse A i)
    q (kernelOrientationSlots κ i)

def growingDensityPinnedFixedSignMarkFactor (W : ℕ) (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (x : KernelFullTable n) (e : Fin n) : ℝ :=
  (x.2 (κ.val e) (growingDensityPinnedColumnOwner r e):ℝ)/(W:ℝ)

def growingDensityPinnedFixedSignTableFactor (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ) (x : KernelFullTable n) : ℝ :=
  let A := growingDensityPinnedTableCapacity W r x.1
  growingDensityPinnedReferenceBranchFactor W r transverse A *
    (∏ e, growingDensityPinnedFixedSignMarkFactor W r κ x e) *
    ∏ i, growingDensityPinnedFixedSignRowFactor W r transverse A q y κ i

theorem growingDensityPinnedFixedSignRowFactor_bounds (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (A : Fin (n+1) → ℕ) (q D : ℝ) (hq : 0≤q) (hq' : q≤1)
    (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (κ : OpenPathEdgeAssignment n)
    (i : Fin (n+1)) :
    Real.exp (-3*D)/3 ≤ growingDensityPinnedFixedSignRowFactor W r transverse A q y κ i ∧
    growingDensityPinnedFixedSignRowFactor W r transverse A q y κ i ≤ Real.exp (2*D)*(1+3*(W:ℝ)) := by
  let β := growingDensityPinnedReferenceBeta W r transverse A i
  have hβ₀ : 0≤β := by unfold β growingDensityPinnedReferenceBeta; split <;> positivity
  have hβ₁ : β≤3*(W:ℝ) := by
    unfold β growingDensityPinnedReferenceBeta
    split
    · positivity
    · by_cases h : A i=0
      · simp [h]
      · have ha : (1:ℝ) ≤ A i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        exact div_le_self (by positivity) ha
  have h := maskedReferenceLocalMinor_envelope (openPathSlots i) (kernelOrientationSlots κ i)
    (one_mem_openPathSlots i) (center_notMem_kernelOrientationSlots κ i) D
    (openPathIncidentLog Fin.succ y i) (openPathIncidentLog Fin.castSucc y i) β q hD
    (abs_openPathIncidentLog_le _ (Fin.succ_injective n) y D hD hy i)
    (abs_openPathIncidentLog_le _ (Fin.castSucc_injective n) y D hD hy i) hβ₀ hq hq'
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hβ₁) (Real.exp_nonneg _))⟩

private theorem growingDensityPinnedFixedSignMarkFactor_nonneg (W : ℕ) (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (x : KernelFullTable n) (e : Fin n) :
    0≤growingDensityPinnedFixedSignMarkFactor W r κ x e := by
  unfold growingDensityPinnedFixedSignMarkFactor
  positivity

theorem growingDensityPinnedFixedSignMarkFactor_le_one {W : ℕ} (hW : 0<W) (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (e : Fin n) : growingDensityPinnedFixedSignMarkFactor W r κ x e ≤ 1 := by
  have hRows := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hx).2 |>.1
  unfold growingDensityPinnedFixedSignMarkFactor
  apply (div_le_one (by exact_mod_cast hW)).mpr
  have h : x.2 (κ.val e) (growingDensityPinnedColumnOwner r e) ≤
      growingDensityPinnedTableCapacity W r x.1 (κ.val e) := by
    rw [← hRows]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  exact_mod_cast h.trans (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))

theorem growingDensityPinnedFixedSignTableFactor_bounds {W : ℕ} (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q D : ℝ) (hq : 0≤q) (hq' : q≤1)
    (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r) :
    0≤growingDensityPinnedFixedSignTableFactor W r transverse κ q y x ∧
    growingDensityPinnedFixedSignTableFactor W r transverse κ q y x ≤
      (Real.exp (2*D)*(1+3*(W:ℝ)))^(n+1) := by
  let A := growingDensityPinnedTableCapacity W r x.1
  let B := growingDensityPinnedReferenceBranchFactor W r transverse A
  let M := ∏ e, growingDensityPinnedFixedSignMarkFactor W r κ x e
  let R := ∏ i, growingDensityPinnedFixedSignRowFactor W r transverse A q y κ i
  let U := Real.exp (2*D)*(1+3*(W:ℝ))
  have hB₀ : 0≤B := by unfold B growingDensityPinnedReferenceBranchFactor; split <;> positivity
  have hB₁ : B≤1 := by
    unfold B growingDensityPinnedReferenceBranchFactor
    split
    · apply (div_le_one (by exact_mod_cast (show 0<W-1 by omega))).mpr
      exact_mod_cast (by simp [A,growingDensityPinnedTableCapacity] : A r≤W-1)
    · exact le_rfl
  have hM₀ : 0≤M := Finset.prod_nonneg fun e _ ↦ growingDensityPinnedFixedSignMarkFactor_nonneg W r κ x e
  have hM₁ : M≤1 := by
    unfold M
    refine (Finset.prod_le_prod₀ (fun e _ ↦ growingDensityPinnedFixedSignMarkFactor_nonneg W r κ x e)
      (fun e _ ↦ growingDensityPinnedFixedSignMarkFactor_le_one (by omega) r κ x hx e)).trans_eq ?_
    simp
  have hRow (i : Fin (n+1)) := growingDensityPinnedFixedSignRowFactor_bounds W r transverse A q D hq hq' hD y hy κ i
  have hR₀ : 0≤R := Finset.prod_nonneg fun i _ ↦ (by positivity : 0≤Real.exp (-3*D)/3).trans (hRow i).1
  change 0≤B*M*R ∧ B*M*R≤U^(n+1)
  refine ⟨mul_nonneg (mul_nonneg hB₀ hM₀) hR₀,?_⟩
  calc
    _ ≤ 1*R := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hB₀ hM₁).trans hB₁) hR₀
    _ ≤ _ := by
      rw [one_mul]
      exact (Finset.prod_le_prod₀ (fun i _ ↦ (by positivity : 0≤Real.exp (-3*D)/3).trans (hRow i).1)
        (fun i _ ↦ (hRow i).2)).trans_eq (by simp [U])

theorem growingDensityPinnedFixedSignTableFactor_lower (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q D : ℝ) (hq : 0≤q) (hq' : q≤1)
    (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (x : KernelFullTable n)
    {c : ℝ} (hc : 0≤c)
    (hBranch : c≤growingDensityPinnedReferenceBranchFactor W r transverse (growingDensityPinnedTableCapacity W r x.1))
    (hMark : ∀ e, c≤growingDensityPinnedFixedSignMarkFactor W r κ x e) :
    (c*(Real.exp (-3*D)/3))^(n+1) ≤ growingDensityPinnedFixedSignTableFactor W r transverse κ q y x := by
  let L := Real.exp (-3*D)/3
  have hL : 0≤L := by unfold L; positivity
  have hE : c^n ≤ ∏ e, growingDensityPinnedFixedSignMarkFactor W r κ x e := by
    calc
      _ = ∏ _ : Fin n,c := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hc) (fun e _ ↦ hMark e)
  have hR : L^(n+1) ≤ ∏ i, growingDensityPinnedFixedSignRowFactor W r transverse
      (growingDensityPinnedTableCapacity W r x.1) q y κ i := by
    calc
      _ = ∏ _ : Fin (n+1),L := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hL) (fun i _ ↦
        (growingDensityPinnedFixedSignRowFactor_bounds W r transverse _ q D hq hq' hD y hy κ i).1)
  change (c*L)^(n+1) ≤ _
  rw [mul_pow,pow_succ' c]
  exact mul_le_mul (mul_le_mul hBranch hE (pow_nonneg hc _) (hc.trans hBranch)) hR
    (pow_nonneg hL _) ((mul_nonneg hc (pow_nonneg hc _)).trans
      (mul_le_mul hBranch hE (pow_nonneg hc _) (hc.trans hBranch)))

end NHBandPoisson
