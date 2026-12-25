module

public import NHBandPoisson.GrowingDensityPinnedFrozenMessages
public import NHBandPoisson.PathTransferContraction

/-! An observable of the central two signs is a single entrywise
insertion in the finite transfer product. The two padding segments then
give precisely the matrix powers in the Perron estimate. -/

@[expose] public noncomputable section

open Set Matrix
open scoped Matrix BigOperators

namespace NHBandPoisson

local notation "SignMatrix" => Matrix (Fin 2) (Fin 2) ℝ
local notation "SignIndices" => Fin 2 × Fin 2 × Fin 2 × Fin 2

variable {m n : ℕ}

def growingDensitySignWindowMiddle (m n : ℕ) : Fin (m+(n+1)) :=
  Fin.natAdd m (0 : Fin (n+1))

def growingDensitySignWindowPair (m n : ℕ) (f : Fin 2 → Fin 2 → ℝ)
    (s : Fin (m+(n+1)+1) → Fin 2) : ℝ :=
  f (s (growingDensitySignWindowMiddle m n).castSucc) (s (growingDensitySignWindowMiddle m n).succ)

def growingDensitySignWindowExpectation (L R : Fin 2 → ℝ)
    (A : Fin (m+(n+1)) → SignMatrix) (f : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (∑ s, growingDensityTransferSignWeight L R A s*growingDensitySignWindowPair m n f s) /
    (∑ s, growingDensityTransferSignWeight L R A s)

def growingDensityPerronPairExpectation (q : ℝ) (f : Fin 2 → Fin 2 → ℝ) : ℝ :=
  let T := kernelReferenceTransfer q
  let P := growingDensityTransferPerronProjection q
  (∑ i,∑ j,T i j*P j i*f i j)/(∑ i,∑ j,T i j*P j i)

private def growingDensity_markedSignTransfer (T : SignMatrix) (f : Fin 2 → Fin 2 → ℝ) : SignMatrix :=
  Matrix.of (fun i j ↦ T i j*f i j)

private theorem growingDensity_signWindow_product_insertion
    (A : Fin m → SignMatrix) (T : SignMatrix) (C : Fin n → SignMatrix)
    (f : Fin 2 → Fin 2 → ℝ) (L R : Fin 2 → ℝ) (s : Fin (m+(n+1)+1) → Fin 2) :
    growingDensityTransferSignWeight L R (Fin.append A (Fin.cons T C)) s*
      growingDensitySignWindowPair m n f s =
    growingDensityTransferSignWeight L R
      (Fin.append A (Fin.cons (growingDensity_markedSignTransfer T f) C)) s := by
  let mid := growingDensitySignWindowMiddle m n
  let v := growingDensitySignWindowPair m n f s
  let old := Fin.append A (Fin.cons T C)
  let new := Fin.append A (Fin.cons (growingDensity_markedSignTransfer T f) C)
  have hFactor (j : Fin (m+(n+1))) :
      new j (s j.castSucc) (s j.succ) =
        old j (s j.castSucc) (s j.succ)*(if j=mid then v else 1) := by
    refine Fin.addCases ?_ ?_ j
    · intro a
      have hn : Fin.castAdd (n+1) a≠mid := by
        intro h
        have h' := congrArg Fin.val h
        have ha := a.isLt
        simp [mid,growingDensitySignWindowMiddle] at h'
        omega
      simp [old,new,hn]
    · intro b
      refine Fin.cases ?_ ?_ b
      · simp [old,new,mid,v,growingDensitySignWindowMiddle,growingDensitySignWindowPair,growingDensity_markedSignTransfer]
      · intro c
        have hn : Fin.natAdd m c.succ≠mid := by
          intro h
          have h' := congrArg Fin.val h
          simp [mid,growingDensitySignWindowMiddle] at h'
        simp [old,new,hn]
  have hP :
      (∏ j,new j (s j.castSucc) (s j.succ))=
        (∏ j,old j (s j.castSucc) (s j.succ))*v := by
    simp_rw [hFactor,Finset.prod_mul_distrib]
    simp
  change L (s 0)*(∏ j,old j (s j.castSucc) (s j.succ))*R (s (Fin.last _))*v =
    L (s 0)*(∏ j,new j (s j.castSucc) (s j.succ))*R (s (Fin.last _))
  rw [hP]
  ring

theorem growingDensity_signWindow_sum_insertion
    (A : Fin m → SignMatrix) (T : SignMatrix) (C : Fin n → SignMatrix)
    (f : Fin 2 → Fin 2 → ℝ) (L R : Fin 2 → ℝ) :
    (∑ s,growingDensityTransferSignWeight L R (Fin.append A (Fin.cons T C)) s*
      growingDensitySignWindowPair m n f s) =
      ∑ p : SignIndices,
        growingDensityTransferLocalWeight T (List.ofFn A).prod (List.ofFn C).prod L R p *
          f p.2.1 p.2.2.1 := by
  let U := growingDensity_markedSignTransfer T f
  let a := (List.ofFn A).prod
  let c := (List.ofFn C).prod
  calc
    _ = ∑ s,growingDensityTransferSignWeight L R (Fin.append A (Fin.cons U C)) s :=
      Finset.sum_congr rfl fun s _ ↦ growingDensity_signWindow_product_insertion A T C f L R s
    _ = (L ᵥ* (a*(U*c))) ⬝ᵥ R := by
      unfold growingDensityTransferSignWeight
      rw [sum_pathWeight_eq_transfer,List.ofFn_fin_append,List.ofFn_succ,List.prod_append,List.prod_cons]
      rfl
    _ = _ := by
      rw [← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul]
      simp_rw [dotProduct,Matrix.vecMul_apply_eq_sum]
      simp only [Fintype.sum_prod_type,growingDensityTransferLocalWeight,
        Fin.sum_univ_two,U,a,c,growingDensity_markedSignTransfer,Matrix.of_apply]
      ring

private theorem growingDensity_matrix_smul_pow (c : ℝ) (T : SignMatrix) (k : ℕ) :
    (c • T)^k=(c^k) • T^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,pow_succ,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem growingDensity_frozenSignWindowExpectation_eq_local {q : ℝ} (hq : 0≤q) (hq' : q<1)
    (L R : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) (m n : ℕ) :
    let T := kernelReferenceTransfer q
    let U := (growingDensityTransferPerronEigenvalue q)⁻¹ • T
    let w := growingDensityTransferLocalWeight T (U^m) (U^n) L R
    growingDensitySignWindowExpectation (m:=m) (n:=n) L R (fun _ ↦ T) f =
      (∑ p : SignIndices,w p*f p.2.1 p.2.2.1)/(∑ p : SignIndices,w p) := by
  intro T U w
  let w₀ := growingDensityTransferLocalWeight T (T^m) (T^n) L R
  let c := (growingDensityTransferPerronEigenvalue q)⁻¹
  have hc : 0<c := inv_pos.mpr (growingDensityTransferPerronEigenvalue_pos hq hq')
  have hConst : Fin.append (fun _ : Fin m ↦ T) (Fin.cons T (fun _ : Fin n ↦ T))=(fun _ ↦ T) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; refine Fin.cases ?_ ?_ j <;> simp
  have hObs (f : Fin 2 → Fin 2 → ℝ) :
      (∑ s,growingDensityTransferSignWeight L R (fun _ ↦ T) s*growingDensitySignWindowPair m n f s) =
        ∑ p : SignIndices,w₀ p*f p.2.1 p.2.2.1 := by
    rw [← hConst,growingDensity_signWindow_sum_insertion,List.ofFn_const,List.ofFn_const,
      List.prod_replicate,List.prod_replicate]
  have hDen : (∑ s,growingDensityTransferSignWeight L R (fun _ : Fin (m+(n+1)) ↦ T) s)=
      ∑ p,w₀ p := by
    simpa only [growingDensitySignWindowPair,mul_one] using hObs (fun _ _ ↦ 1)
  have hScale (p : SignIndices) : w p=(c^m*c^n)*w₀ p := by
    unfold w U
    rw [growingDensity_matrix_smul_pow,growingDensity_matrix_smul_pow]
    simp only [growingDensityTransferLocalWeight,Matrix.smul_apply,smul_eq_mul,w₀,c]
    ring
  unfold growingDensitySignWindowExpectation
  rw [hObs,hDen]
  simp_rw [hScale,mul_assoc (c^m*c^n),← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (mul_pos (pow_pos hc _) (pow_pos hc _)).ne']

theorem exists_growingDensity_frozenSignWindow_geometric {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1) :
    ∃ ρ ∈ Ico (0:ℝ) 1, ∀ q∈Icc 0 Q, ∀ m n : ℕ, ∀ L R : Fin 2 → ℝ,
      (∀ i,0≤L i) → (∀ j,0≤R j) → (∃ i,0<L i) → (∃ j,0<R j) →
      ∀ (f : Fin 2 → Fin 2 → ℝ) (B : ℝ), (∀ i j,|f i j|≤B) →
      let e := ρ^m+ρ^n+ρ^m*ρ^n
      e<1 →
        |growingDensitySignWindowExpectation (m:=m) (n:=n) L R (fun _ ↦ kernelReferenceTransfer q) f -
            growingDensityPerronPairExpectation q f|≤2*B*e/(1-e) := by
  obtain ⟨ρ,hρ,h⟩ := exists_growingDensityTransfer_uniform_local_observable hQ₀ hQ₁
  refine ⟨ρ,hρ,?_⟩
  intro q hq m n L R hL hR hLp hRp f B hB e he
  have hq₁ : q<1 := hq.2.trans_lt hQ₁
  have hDiff := (h q hq m n L R hL hR hLp hRp
    (fun p : SignIndices ↦ f p.2.1 p.2.2.1) B (fun p ↦ hB _ _) he).2
  rw [growingDensity_frozenSignWindowExpectation_eq_local hq.1 hq₁ L R f m n]
  unfold growingDensityPerronPairExpectation
  rw [← growingDensityTransferLocalWeight_perron_pair_expectation hq.1 hq₁ L R hL hR hLp hRp f]
  exact hDiff

theorem exists_growingDensity_actualSignWindow_geometric {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1) :
    ∃ ρ ∈ Ico (0:ℝ) 1, ∀ q∈Icc 0 Q, ∀ m n : ℕ, ∀ L R : Fin 2 → ℝ,
      (∀ i,0≤L i) → (∀ j,0≤R j) → (∃ i,0<L i) → (∃ j,0<R j) →
      ∀ (A : Fin (m+(n+1)) → SignMatrix) (ε : ℝ), 0≤ε → ε≤1 →
      (∀ a i j, |A a i j-kernelReferenceTransfer q i j|≤ε*kernelReferenceTransfer q i j) →
      ∀ (f : Fin 2 → Fin 2 → ℝ) (B : ℝ), (∀ i j, |f i j|≤B) →
      let d := Real.exp (((m+(n+1):ℕ):ℝ)*ε)-1
      let e := ρ^m+ρ^n+ρ^m*ρ^n
      d<1 → e<1 →
        (0<∑ s,growingDensityTransferSignWeight L R A s) ∧
          |growingDensitySignWindowExpectation L R A f-growingDensityPerronPairExpectation q f|≤
            2*B*d/(1-d)+2*B*e/(1-e) := by
  obtain ⟨ρ,hρ,h⟩ := exists_growingDensity_frozenSignWindow_geometric hQ₀ hQ₁
  refine ⟨ρ,hρ,?_⟩
  intro q hq m n L R hL hR hLp hRp A ε hε hε₁ hA f B hB d e hd he
  let M := growingDensitySignWindowExpectation L R A f
  let M₀ := growingDensitySignWindowExpectation (m:=m) (n:=n) L R (fun _ ↦ kernelReferenceTransfer q) f
  let P := growingDensityPerronPairExpectation q f
  have hclose := abs_growingDensityTransferSignExpectation_perturb hq.1 (hq.2.trans_lt hQ₁)
    (show 0<m+(n+1) by omega) L R hL hR hLp hRp A ε hε hε₁ hA
    (growingDensitySignWindowPair m n f) B (fun _ ↦ hB _ _) hd
  refine ⟨hclose.1,?_⟩
  change |M-P|≤_
  exact (abs_sub_le M M₀ P).trans (add_le_add hclose.2 (h q hq m n L R hL hR hLp hRp f B hB he))

end NHBandPoisson
