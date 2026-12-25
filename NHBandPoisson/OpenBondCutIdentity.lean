module

public import NHBandPoisson.OpenDeletedBlockGeometry

/-! A Green block crossing an open-chain cut factors through the Green
block of the left restriction and the single directed joining bond. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

theorem submatrix_inv_cross_eq_of_left {F I J K : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (M : Matrix K K F) (e : I ⊕ J ≃ K) (hM : M.det≠0)
    (hA : (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det≠0) :
    M⁻¹.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) =
      -((M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))⁻¹ * M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) *
        M⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
  let T := M.submatrix e e
  let G := M⁻¹.submatrix e e
  have hT : T*G=1 := by
    unfold T G
    rw [Matrix.submatrix_mul_equiv _ _ _ e,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
      Matrix.submatrix_one_equiv]
  have hTG : (Matrix.fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂) *
      (Matrix.fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂)=1 := by
    rw [Matrix.fromBlocks_toBlocks,Matrix.fromBlocks_toBlocks]
    exact hT
  have hZero : (1 : Matrix (I⊕J) (I⊕J) F).toBlocks₁₂=0 := by
    ext i j
    simp [Matrix.toBlocks₁₂]
  have h := congrArg Matrix.toBlocks₁₂ hTG
  rw [Matrix.fromBlocks_multiply,Matrix.toBlocks_fromBlocks₁₂,hZero] at h
  have hA' : T.toBlocks₁₁.det≠0 := hA
  have h' := congrArg (T.toBlocks₁₁⁻¹*·) h
  rw [Matrix.mul_add,← Matrix.mul_assoc T.toBlocks₁₁⁻¹ T.toBlocks₁₁ G.toBlocks₁₂,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA'),Matrix.one_mul,Matrix.mul_zero] at h'
  have h'' := eq_neg_of_add_eq_zero_left h'
  rw [← Matrix.mul_assoc] at h''
  exact h''

theorem mul_middle_eq_supportedBoundary {I J A B U V F : Type*}
    [Fintype A] [Fintype B] [Fintype U] [Fintype V] [Semiring F]
    (L : Matrix I A F) (M : Matrix A B F) (R : Matrix B J F)
    (u : U ↪ A) (v : V ↪ B) (hu : ∀ a∉Set.range u, ∀ b, M a b=0)
    (hv : ∀ b∉Set.range v, ∀ a, M a b=0) :
    L*M*R=L.submatrix id u*M.submatrix u v*R.submatrix v id := by
  have h (i : I) (b : B) (hb : b∉Set.range v) : (L*M) i b=0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hv b hb a,mul_zero]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,sum_eq_sum_embedding_of_zero_off_range v
    (fun b ↦ (L*M) i b*R b j) (fun b hb ↦ by rw [h i b hb,zero_mul])]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.submatrix_apply]
  congr 1
  rw [Matrix.mul_apply,Matrix.mul_apply,sum_eq_sum_embedding_of_zero_off_range u
    (fun a ↦ L i a*M a (v b)) (fun a ha ↦ by rw [hu a ha,mul_zero])]
  rfl

variable {W p q : ℕ}

def openCutSiteEquiv (W p q : ℕ) : Site W p ⊕ Site W q ≃ Site W (p+q) :=
  (Equiv.sumProdDistrib (Fin p) (Fin q) (Fin W)).symm.trans
    (finSumFinEquiv.prodCongr (Equiv.refl _))

def openCutLeftSite (q : ℕ) (i : Site W p) : Site W (p+q) := (i.1.castAdd q,i.2)

def openCutRightSite (p : ℕ) (i : Site W q) : Site W (p+q) := (i.1.natAdd p,i.2)

def openCutLeftMatrix (A : BandMatrix W (p+q)) : BandMatrix W p :=
  A.submatrix (openCutLeftSite q) (openCutLeftSite q)

theorem openAdjacent_cut_iff (a : Fin p) (b : Fin q) :
    OpenAdjacent (a.castAdd q) (b.natAdd p) ↔ a.val+1=p ∧ b.val=0 := by
  constructor
  · rintro (h|h|h)
    · have h' := congrArg Fin.val h
      change a.val=p+b.val at h'
      have := a.isLt
      omega
    · change a.val+1=p+b.val at h
      have := a.isLt
      omega
    · change p+b.val+1=a.val at h
      have := a.isLt
      omega
  · rintro ⟨h₁,h₂⟩
    exact Or.inr (Or.inl (by change a.val+1=p+b.val; omega))

theorem extractBlock_inv_openCut_step (A : BandMatrix W ((p+1)+(q+1)))
    (hA : openPathSupportedMatrix A) (hM : A.det≠0)
    (hL : (openCutLeftMatrix (p := p+1) (q := q+1) A).det≠0)
    (i : Fin (p+1)) (j : Fin (q+1)) :
    extractBlock A⁻¹ (i.castAdd (q+1)) (j.natAdd (p+1)) =
      -(extractBlock (openCutLeftMatrix A)⁻¹ i (Fin.last p) *
        extractBlock A ((Fin.last p).castAdd (q+1)) ((0 : Fin (q+1)).natAdd (p+1)) *
        extractBlock A⁻¹ ((0 : Fin (q+1)).natAdd (p+1)) (j.natAdd (p+1))) := by
  let e := openCutSiteEquiv W (p+1) (q+1)
  let L := (openCutLeftMatrix (p := p+1) (q := q+1) A)⁻¹.submatrix (fun r : Fin W ↦ (i,r)) id
  let B := A.submatrix (openCutLeftSite (q+1)) (openCutRightSite (p+1))
  let R := A⁻¹.submatrix (openCutRightSite (p+1)) (fun r : Fin W ↦ openCutRightSite (p+1) (j,r))
  let u := blockSiteEmbedding W (Fin.last p)
  let v := blockSiteEmbedding W (0 : Fin (q+1))
  have h := submatrix_inv_cross_eq_of_left A e hM hL
  have hE : extractBlock A⁻¹ (i.castAdd (q+1)) (j.natAdd (p+1))=-(L*B*R) := by
    ext a b
    exact congrArg (fun C : Matrix (Site W (p+1)) (Site W (q+1)) ℂ ↦ C (i,a) (j,b)) h
  have hu (a : Site W (p+1)) (ha : a∉Set.range u) (b : Site W (q+1)) : B a b=0 := by
    apply hA
    intro hadj
    have hl := ((openAdjacent_cut_iff a.1 b.1).mp hadj).1
    exact ha ⟨a.2,Prod.ext (Fin.ext (by change p=a.1.val; omega)) rfl⟩
  have hv (b : Site W (q+1)) (hb : b∉Set.range v) (a : Site W (p+1)) : B a b=0 := by
    apply hA
    intro hadj
    have hl := ((openAdjacent_cut_iff a.1 b.1).mp hadj).2
    exact hb ⟨b.2,Prod.ext (Fin.ext hl.symm) rfl⟩
  rw [hE,mul_middle_eq_supportedBoundary L B R u v hu hv]
  rfl

end NHBandPoisson
