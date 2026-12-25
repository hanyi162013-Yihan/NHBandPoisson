module

public import NHBandPoisson.GrowingDensityPinnedFrozenTransfer
public import NHBandPoisson.GrowingDensityTransferLocalObservable

/-! Freeze the transfer factors of a finite pinned window while retaining
arbitrary nonnegative messages at both ends. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {k m : ℕ}

def growingDensityTransferSignWeight (L R : Fin 2 → ℝ)
    (T : Fin k → Matrix (Fin 2) (Fin 2) ℝ) (s : Fin (k+1) → Fin 2) : ℝ :=
  L (s 0) * (∏ j, T j (s j.castSucc) (s j.succ)) * R (s (Fin.last k))

private theorem growingDensity_abs_prod_sub_le_of_relative {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (e : ℝ) (he : 0≤e) (he' : e≤1) (hb : ∀ j,0≤b j)
    (hClose : ∀ j, |a j-b j|≤e*b j) :
    |(∏ j,a j)-(∏ j,b j)|≤(Real.exp ((Fintype.card ι:ℝ)*e)-1)*(∏ j,b j) := by
  let B := ∏ j,b j
  let A := ∏ j,a j
  let n := Fintype.card ι
  have hB : 0≤B := Finset.prod_nonneg fun j _ ↦ hb j
  have h₀ : (1-e)^n*B≤A := by
    unfold A B n
    rw [← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (sub_nonneg.mpr he') (hb j))
    intro j _
    linarith only [(abs_le.mp (hClose j)).1]
  have h₁ : A≤(1+e)^n*B := by
    unfold A B n
    rw [← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
    have ha (j : ι) : 0≤a j := by
      have hl : (1-e)*b j≤a j := by linarith only [(abs_le.mp (hClose j)).1]
      exact (mul_nonneg (sub_nonneg.mpr he') (hb j)).trans hl
    apply Finset.prod_le_prod₀ (fun j _ ↦ ha j)
    intro j _
    linarith only [(abs_le.mp (hClose j)).2]
  have hBern (j : ℕ) : 1-(j:ℝ)*e≤(1-e)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Nat.cast_succ]
      calc
        _ ≤ (1-(j:ℝ)*e)*(1-e) := by
          nlinarith only [mul_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) (sq_nonneg e)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he')
  have hExp := Real.add_one_le_exp ((n:ℝ)*e)
  have hLower : (1-(n:ℝ)*e)*B≤A := (mul_le_mul_of_nonneg_right (hBern n) hB).trans h₀
  have hUpper : A≤Real.exp ((n:ℝ)*e)*B := by
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hB)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp e]) _
  change |A-B|≤(Real.exp ((n:ℝ)*e)-1)*B
  have hEn : (n:ℝ)*e≤Real.exp ((n:ℝ)*e)-1 := by linarith only [hExp]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_right hEn hB,hLower],by linarith only [hUpper]⟩

theorem abs_growingDensityTransferSignExpectation_perturb {q : ℝ} (hq : 0≤q) (hq' : q<1)
    (hk : 0<k) (L R : Fin 2 → ℝ) (hL : ∀ i,0≤L i) (hR : ∀ i,0≤R i)
    (hLpos : ∃ i,0<L i) (hRpos : ∃ i,0<R i)
    (T : Fin k → Matrix (Fin 2) (Fin 2) ℝ) (e : ℝ) (he : 0≤e) (he' : e≤1)
    (hClose : ∀ a i j, |T a i j-kernelReferenceTransfer q i j|≤e*kernelReferenceTransfer q i j)
    (f : (Fin (k+1) → Fin 2) → ℝ) (B : ℝ) (hF : ∀ s, |f s|≤B) :
    let w := growingDensityTransferSignWeight L R T
    let v := growingDensityTransferSignWeight L R (fun _ ↦ kernelReferenceTransfer q)
    let d := Real.exp ((k:ℝ)*e)-1
    d<1 → (0<∑ s,w s) ∧
      |(∑ s,w s*f s)/(∑ s,w s)-(∑ s,v s*f s)/(∑ s,v s)|≤2*B*d/(1-d) := by
  intro w v d hd
  have hT (i j : Fin 2) := kernelReferenceTransfer_pos hq hq' i j
  have hv (s : Fin (k+1) → Fin 2) : 0≤v s := by
    unfold v growingDensityTransferSignWeight
    exact mul_nonneg (mul_nonneg (hL _) (Finset.prod_nonneg fun j _ ↦ (hT _ _).le)) (hR _)
  have hV : 0<∑ s,v s := by
    obtain ⟨i,hi⟩ := hLpos
    obtain ⟨j,hj⟩ := hRpos
    let s (u : Fin (k+1)) := if u=0 then i else j
    have hne : Fin.last k≠0 := by
      intro h
      have h' := congrArg Fin.val h
      change k=0 at h'
      omega
    have h₀ : 0<v s := by
      unfold v growingDensityTransferSignWeight
      rw [show s 0=i by simp [s],show s (Fin.last k)=j by simp [s,hne]]
      exact mul_pos (mul_pos hi (Finset.prod_pos fun u _ ↦ hT _ _)) hj
    exact h₀.trans_le (Finset.single_le_sum (fun u _ ↦ hv u) (Finset.mem_univ s))
  have hd₀ : 0≤d := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hRel (s : Fin (k+1) → Fin 2) : |w s-v s|≤d*v s := by
    let A := ∏ j,T j (s j.castSucc) (s j.succ)
    let V := ∏ j : Fin k,kernelReferenceTransfer q (s j.castSucc) (s j.succ)
    let c := L (s 0)*R (s (Fin.last k))
    have hc : 0≤c := mul_nonneg (hL _) (hR _)
    have hProd : |A-V|≤d*V := by
      simpa only [A,V,d,Fintype.card_fin] using
        growingDensity_abs_prod_sub_le_of_relative
          (fun j ↦ T j (s j.castSucc) (s j.succ))
          (fun j : Fin k ↦ kernelReferenceTransfer q (s j.castSucc) (s j.succ))
          e he he' (fun j ↦ (hT _ _).le) (fun j ↦ hClose j _ _)
    change |L (s 0)*A*R (s (Fin.last k))-L (s 0)*V*R (s (Fin.last k))|≤
      d*(L (s 0)*V*R (s (Fin.last k)))
    rw [show L (s 0)*A*R (s (Fin.last k))-L (s 0)*V*R (s (Fin.last k))=c*(A-V) by unfold c; ring,
      abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hProd hc).trans_eq (by unfold c; ring)
  exact abs_growingDensity_normalizedWeightedSum_sub_le_of_relative w v f hv hV hd₀ hd hRel hF

theorem exists_growingDensityPinnedFrozenMessages_relative {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1) :
    ∃ C≥0, ∀ q∈Icc 0 Q, ∀ ε : ℝ, 0≤ε → ε≤(1-Q)/2 →
      ∀ (k : ℕ), 0<k → ∀ (a bp bm x y : Fin k → ℝ),
        (∀ j, |a j-(1-q)|≤ε ∧ |bp j-(1-q)/3|≤ε ∧ |bm j-(1-q)/3|≤ε ∧ |x j|≤ε ∧ |y j|≤ε) →
        ∀ (L R : Fin 2 → ℝ), (∀ i,0≤L i) → (∀ i,0≤R i) → (∃ i,0<L i) → (∃ i,0<R i) →
        ∀ (f : (Fin (k+1) → Fin 2) → ℝ) (B : ℝ), (∀ s, |f s|≤B) →
        let w := growingDensityTransferSignWeight L R (fun j ↦ kernelInteriorTransfer q (a j) (bp j) (bm j) (x j) (y j))
        let v := growingDensityTransferSignWeight L R (fun _ ↦ kernelReferenceTransfer q)
        let d := Real.exp ((k:ℝ)*(C*ε))-1
        C*ε≤1 → d<1 → (0<∑ s,w s) ∧
          |(∑ s,w s*f s)/(∑ s,w s)-(∑ s,v s*f s)/(∑ s,v s)|≤2*B*d/(1-d) := by
  obtain ⟨C,hC,h⟩ := exists_growingDensityPinnedFrozenTransfer_relative hQ₀ hQ₁
  refine ⟨C,hC,?_⟩
  intro q hq ε hε he k hk a bp bm x y hLocal L R hL hR hLpos hRpos f B hF w v d hOne hd
  apply abs_growingDensityTransferSignExpectation_perturb hq.1 (hq.2.trans_lt hQ₁) hk L R hL hR hLpos hRpos
    (fun j ↦ kernelInteriorTransfer q (a j) (bp j) (bm j) (x j) (y j)) (C*ε) (mul_nonneg hC hε) hOne _ f B hF hd
  intro j i l
  obtain ⟨ha,hbp,hbm,hx,hy⟩ := hLocal j
  exact h q hq ε hε he _ _ _ _ _ ha hbp hbm hx hy i l

end NHBandPoisson
