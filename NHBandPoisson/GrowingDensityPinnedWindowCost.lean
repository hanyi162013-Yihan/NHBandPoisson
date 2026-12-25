module

public import NHBandPoisson.GrowingDensityEndpointRowCost
public import NHBandPoisson.GrowingDensityPinnedWindowGluing

/-! The refilled window pays a quadratic reference cost only on the
interior rows incident to fixed exterior fluxes. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

def growingDensityPinnedWindowBoundaryRow (R : Finset (Fin (n+1))) (i : Fin (n+1)) : Prop :=
  ∃ e : Fin n, growingDensityPinnedWindowCut R e ∧ PathIncident i e

def growingDensityPinnedWindowBoundaryRows (R : Finset (Fin (n+1))) : Finset (Fin (n+1)) := by
  classical
  exact R.filter (growingDensityPinnedWindowBoundaryRow R)

theorem mem_growingDensityPinnedWindowBoundaryRows (R : Finset (Fin (n+1))) (i : Fin (n+1)) :
    i∈growingDensityPinnedWindowBoundaryRows R ↔ i∈R ∧ growingDensityPinnedWindowBoundaryRow R i := by
  classical
  exact Finset.mem_filter

theorem growingDensityPinnedWindowBoundaryRows_card_interval_le_two (l u : Fin (n+1)) :
    (growingDensityPinnedWindowBoundaryRows
      (Finset.univ.filter fun i : Fin (n+1) ↦ l.val ≤ i.val ∧ i.val ≤ u.val)).card≤2 := by
  let R := Finset.univ.filter fun i : Fin (n+1) ↦ l.val ≤ i.val ∧ i.val ≤ u.val
  have hR (i : Fin (n+1)) : i∈R ↔ l.val ≤ i.val ∧ i.val ≤ u.val := by simp [R]
  have hSub : growingDensityPinnedWindowBoundaryRows R ⊆ ({l,u} : Finset (Fin (n+1))) := by
    intro i hi
    obtain ⟨hi, e, he, hInc⟩ := (mem_growingDensityPinnedWindowBoundaryRows R i).mp hi
    have h := (hR i).mp hi
    rcases hInc with hLeft|hRight
    · have hNot : e.succ∉R := fun h' ↦ he.2 ⟨hLeft ▸ hi,h'⟩
      have hNot' := mt (hR e.succ).mpr hNot
      have hv : i.val=e.val := congrArg Fin.val hLeft
      simp only [Fin.val_succ] at hNot'
      have hv' : i.val=u.val := by omega
      simp [Fin.ext hv']
    · have hNot : e.castSucc∉R := fun h' ↦ he.2 ⟨h',hRight ▸ hi⟩
      have hNot' := mt (hR e.castSucc).mpr hNot
      have hv : i.val=e.val+1 := congrArg Fin.val hRight
      simp only [Fin.val_castSucc] at hNot'
      have hv' : i.val=l.val := by omega
      simp [Fin.ext hv']
  exact (Finset.card_le_card hSub).trans ((Finset.card_insert_le l {u}).trans_eq (by simp))

theorem growingDensityPinnedWindowWitness_offDiag (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) (i j : Fin (n+1))
    (hij : i.val+1=j.val ∨ j.val+1=i.val) :
    ∃ e : Fin n, PathIncident i e ∧
      (growingDensityPinnedWindowWitness W r q R x).2 i j =
        if growingDensityPinnedWindowEdge R e then (W-kernelBalancedLevel W q)/3 else x.2 e.castSucc e.succ := by
  rcases hij with h|h
  · let e : Fin n := ⟨i.val,by have := j.isLt; omega⟩
    have hi : e.castSucc=i := Fin.ext rfl
    have hj : e.succ=j := Fin.ext h
    refine ⟨e,Or.inl hi.symm,?_⟩
    simpa only [hi,hj] using growingDensityPinnedWindowWitness_edge W r q R x e
  · let e : Fin n := ⟨j.val,by have := i.isLt; omega⟩
    have hj : e.castSucc=j := Fin.ext rfl
    have hi : e.succ=i := Fin.ext h
    refine ⟨e,Or.inr hi.symm,?_⟩
    have hh : (growingDensityPinnedWindowWitness W r q R x).2 i j =
        (growingDensityPinnedWindowWitness W r q R x).2 j i :=
      growingDensityPathFluxTable_comm _ _ i j
    rw [hh]
    simpa only [hi,hj] using growingDensityPinnedWindowWitness_edge W r q R x e

private theorem growingDensityPinnedWindowWitness_two_slots (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) (i : Fin (n+1))
    (hi : i∈R) (h0 : 0 < i.val) (hN : i.val < n) (j : Fin 3) (hj : j≠1) (η : ℕ)
    (hCut : ∀ e, growingDensityPinnedWindowCut R e →
      x.2 e.castSucc e.succ≤(W-kernelBalancedLevel W q)/3+η ∧
      (W-kernelBalancedLevel W q)/3≤x.2 e.castSucc e.succ+η) :
    let b := (W-kernelBalancedLevel W q)/3
    let c := pathNominalRow (growingDensityPinnedWindowWitness W r q R x).2 i j
    (c≤b+η ∧ b≤c+η) ∧ (¬growingDensityPinnedWindowBoundaryRow R i → c=b) := by
  let b := (W-kernelBalancedLevel W q)/3
  have hS (k : Fin 3) : k∈openPathSlots i := by fin_cases k <;> simp [openPathSlots,h0,hN]
  have hc : pathNominalColumn i 1=i := by simp [pathNominalColumn]
  have hne : i≠pathNominalColumn i j := by
    intro h
    apply hj
    exact pathNominalColumn_injective_onSlots i j 1 (hS j) (hS 1) (h.symm.trans hc.symm)
  have hAdj := pathNominalColumn_adjacent i j (hS j)
  obtain ⟨e,he,hVal⟩ := growingDensityPinnedWindowWitness_offDiag W r q R x i
    (pathNominalColumn i j) (hAdj.resolve_left hne)
  change (_ ∧ _) ∧ _
  simp only [pathNominalRow,ite_eq_left (hS j),hVal]
  by_cases h : growingDensityPinnedWindowEdge R e
  · simp [h]
  · have hR : e.castSucc∈R ∨ e.succ∈R := he.elim (fun h' ↦ Or.inl (h' ▸ hi)) (fun h' ↦ Or.inr (h' ▸ hi))
    have hE : growingDensityPinnedWindowCut R e := ⟨hR,h⟩
    exact ⟨by simpa only [ite_eq_right h,b] using hCut e hE,
      fun hn ↦ (hn ⟨e,hE,he⟩).elim⟩

def growingDensityPinnedWindowReferenceProduct (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) : ℝ :=
  ∏ i ∈ R, kernelPoissonWeight ((W:ℝ)*q) (x.1 i) *
    kernelMultinomialWeight (growingDensityPinnedTableCapacity W r x.1 i) (pathNominalRow x.2 i)

theorem growingDensityPinnedWindowWitness_referenceProduct_lower (hW : 0<W)
    (r : Fin (n+1)) (q : ℝ) (hq : 0≤q) (hq' : q<1)
    (R : Finset (Fin (n+1))) (hInterior : ∀ i∈R, 0 < i.val ∧ i.val < n)
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r) (η : ℕ)
    (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3)
    (hCut : ∀ e, growingDensityPinnedWindowCut R e →
      x.2 e.castSucc e.succ≤(W-kernelBalancedLevel W q)/3+η ∧
      (W-kernelBalancedLevel W q)/3≤x.2 e.castSucc e.succ+η) :
    (Real.exp (-11)/((W:ℝ)+1)^4)^R.card *
      Real.exp (-(9*(2*(η:ℝ)+3)^2/(((W-kernelBalancedLevel W q-1:ℕ):ℝ))) *
        ((growingDensityPinnedWindowBoundaryRows R).card:ℝ)) ≤
      growingDensityPinnedWindowReferenceProduct W r q R (growingDensityPinnedWindowWitness W r q R x) := by
  classical
  let u := growingDensityPinnedWindowWitness W r q R x
  let L := kernelBalancedLevel W q
  let a₀ := W-L
  let b := a₀/3
  let A := growingDensityPinnedTableCapacity W r u.1
  let C (i : Fin (n+1)) := pathNominalRow u.2 i
  let m := a₀-1
  let K := growingDensityPinnedWindowBoundaryRows R
  let cost := 9*(2*(η:ℝ)+3)^2/(m:ℝ)
  let p := Real.exp (-2)/((W:ℝ)+1)
  let d := Real.exp (-9)/((W:ℝ)+1)^3
  let f (i : Fin (n+1)) := if i∈K then Real.exp (-cost) else 1
  have hb : 2*η+2≤b := hLarge
  have hA₀ : 3*b≤a₀ := by dsimp only [b]; omega
  have hA₁ : a₀≤3*b+2 := by dsimp only [b]; omega
  have hm : 0<m := by dsimp only [m]; omega
  have hU := growingDensityPinnedWindowWitness_feasible hW r q hq hq' R x hx η
    (show 2*(b+η)+1≤a₀ by omega) (fun e he ↦ (hCut e he).1)
  obtain ⟨hRow,_,hS⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hU).2
  have hl (i : Fin (n+1)) (hi : i∈R) : u.1 i=L := by simp [u,growingDensityPinnedWindowWitness,hi,L]
  have ha (i : Fin (n+1)) (hi : i∈R) : m≤A i ∧ A i≤a₀ := by
    unfold A growingDensityPinnedTableCapacity
    rw [hl i hi]
    dsimp only [m,a₀]
    split_ifs <;> omega
  have hW_A (i : Fin (n+1)) : A i≤W := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hp : p≤kernelPoissonWeight ((W:ℝ)*q) L := by
    refine le_trans ?_ (kernelPoissonWeight_floor_lower ((W:ℝ)*q) L
      (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _).le)
    have hL : (L:ℝ)≤W := by exact_mod_cast (kernelBalancedLevel_le hW hq hq').trans (Nat.sub_le _ _)
    exact div_le_div₀ (Real.exp_pos _).le le_rfl (by positivity) (add_le_add hL le_rfl)
  have hM (i : Fin (n+1)) (hi : i∈R) : d*f i≤kernelMultinomialWeight (A i) (C i) := by
    have hN : ∑ j : Fin 3,C i j=A i := (sum_pathNominalRow u.2 i (hS i)).trans (hRow i)
    have hSum := hN
    rw [Fin.sum_univ_three] at hSum
    obtain ⟨h0,hN'⟩ := hInterior i hi
    have hOff0 := growingDensityPinnedWindowWitness_two_slots W r q R x i hi h0 hN' 0 (by decide) η hCut
    have hOff2 := growingDensityPinnedWindowWitness_two_slots W r q R x i hi h0 hN' 2 (by decide) η hCut
    change (C i 0≤b+η ∧ b≤C i 0+η) ∧ (¬growingDensityPinnedWindowBoundaryRow R i → C i 0=b) at hOff0
    change (C i 2≤b+η ∧ b≤C i 2+η) ∧ (¬growingDensityPinnedWindowBoundaryRow R i → C i 2=b) at hOff2
    obtain ⟨⟨h0u,h0l⟩,h0e⟩ := hOff0
    obtain ⟨⟨h2u,h2l⟩,h2e⟩ := hOff2
    have hAl : 3*b≤A i+1 := by have := (ha i hi).1; dsimp only [m] at *; omega
    have hAu : A i≤3*b+2 := (ha i hi).2.trans hA₁
    have hAW : (A i:ℝ)≤W := by exact_mod_cast hW_A i
    have hDen : ((A i:ℝ)+1)^3≤((W:ℝ)+1)^3 :=
      pow_le_pow_left₀ (by positivity) (add_le_add hAW le_rfl) _
    have hAl' : 3*(b:ℝ)≤(A i:ℝ)+1 := by exact_mod_cast hAl
    have hAu' : (A i:ℝ)≤3*(b:ℝ)+2 := by exact_mod_cast hAu
    by_cases hK : i∈K
    · have hNearNat (j : Fin 3) :
          0<C i j ∧ C i j≤b+(2*η+2) ∧ b≤C i j+(2*η+2) := by
        fin_cases j
        · change 0<C i 0 ∧ C i 0≤b+(2*η+2) ∧ b≤C i 0+(2*η+2)
          omega
        · change 0<C i 1 ∧ C i 1≤b+(2*η+2) ∧ b≤C i 1+(2*η+2)
          omega
        · change 0<C i 2 ∧ C i 2≤b+(2*η+2) ∧ b≤C i 2+(2*η+2)
          omega
      have hPos (j : Fin 3) : 0<C i j := (hNearNat j).1
      have hNear (j : Fin 3) : |(C i j:ℝ)-(A i:ℝ)/3|≤2*(η:ℝ)+3 := by
        obtain ⟨_,hu,hd⟩ := hNearNat j
        have hu' : (C i j:ℝ)≤(b:ℝ)+(2*(η:ℝ)+2) := by exact_mod_cast hu
        have hd' : (b:ℝ)≤(C i j:ℝ)+(2*(η:ℝ)+2) := by exact_mod_cast hd
        exact abs_le.mpr ⟨by linarith only [hd',hAu'],by linarith only [hu',hAl']⟩
      have hAm : (m:ℝ)≤A i := by exact_mod_cast (ha i hi).1
      have hm' : (0:ℝ)<m := by exact_mod_cast hm
      have hcost : 9*(2*(η:ℝ)+3)^2/(A i:ℝ)≤cost :=
        div_le_div_of_nonneg_left (by positivity) hm' hAm
      have hExp : Real.exp (-9)*Real.exp (-cost)≤Real.exp (-(9*(2*(η:ℝ)+3)^2/(A i:ℝ))-3) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hcost])
      refine le_trans ?_ (growingDensityMultinomial_uniform_deviation_lower (A i) (C i)
        (hm.trans_le (ha i hi).1) hN hPos _ hNear)
      simp only [f,ite_eq_left hK,d,div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) hExp (by positivity) hDen
    · have hNo : ¬growingDensityPinnedWindowBoundaryRow R i :=
        fun h ↦ hK ((mem_growingDensityPinnedWindowBoundaryRows R i).mpr ⟨hi,h⟩)
      have he0 := h0e hNo
      have he2 := h2e hNo
      have hSum' : (C i 1:ℝ)+2*(b:ℝ)=A i := by
        have hn : C i 1+2*b=A i := by omega
        exact_mod_cast hn
      have hNear (j : Fin 3) : (C i j:ℝ)≤(A i:ℝ)/3+2 := by
        fin_cases j
        · change (C i 0:ℝ)≤_
          rw [he0]
          linarith only [hAl']
        · change (C i 1:ℝ)≤_
          linarith only [hSum',hAu']
        · change (C i 2:ℝ)≤_
          rw [he2]
          linarith only [hAl']
      refine le_trans ?_ (kernelMultinomialWeight_nearBalanced_lower _ _ hN hNear)
      simp only [f,ite_eq_right hK,mul_one,d]
      exact div_le_div₀ (Real.exp_nonneg _) le_rfl (by positivity) hDen
  have hf (i : Fin (n+1)) : 0≤f i := by unfold f; split <;> positivity
  have hF : ∏ i∈R,f i = Real.exp (-cost*(K.card:ℝ)) := by
    have hSub : K⊆R := fun i hi ↦ ((mem_growingDensityPinnedWindowBoundaryRows R i).mp hi).1
    have he : R.filter (fun i ↦ i∈K)=K := by ext i; simp only [Finset.mem_filter]; exact ⟨And.right,fun h ↦ ⟨hSub h,h⟩⟩
    unfold f
    rw [← Finset.prod_filter,he,Finset.prod_const,← Real.exp_nat_mul,mul_comm]
  have hpd : p*d=Real.exp (-11)/((W:ℝ)+1)^4 := by
    unfold p d
    rw [div_mul_div_comm,← Real.exp_add]
    norm_num
    ring
  change _ ≤ ∏ i∈R,kernelPoissonWeight ((W:ℝ)*q) (u.1 i)*kernelMultinomialWeight (A i) (C i)
  calc
    _ = (p*d)^R.card*∏ i∈R,f i := by rw [hpd,hF]
    _ = ∏ i∈R,p*(d*f i) := by simp_rw [← mul_assoc,Finset.prod_mul_distrib,Finset.prod_const,mul_pow]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (by unfold p; positivity)
        (mul_nonneg (by unfold d; positivity) (hf i)))
      intro i hi
      rw [hl i hi]
      exact mul_le_mul hp (hM i hi) (mul_nonneg (by unfold d; positivity) (hf i))
        ((by unfold p; positivity : 0≤p).trans hp)

end NHBandPoisson
