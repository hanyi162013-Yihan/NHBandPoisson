module

public import NHBandPoisson.TwoLineProjection
public import NHBandPoisson.Model

/-! A band-supported matrix shifts two prescribed eigenvalues together.
Its squared Frobenius norm is bounded by twice the number of blocks. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev AllowedBlockSites (W : ℕ) {ℓ : ℕ} (R : Fin ℓ → Fin ℓ → Prop) (b : Fin ℓ) :=
  {j : Site W ℓ // R b j.1}

theorem exists_supportedTranslation_fixes_two
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hR : ∀ b, R b b)
    (v w : BandVector W ℓ) :
    ∃ P : BandMatrix W ℓ, (∀ i j, ¬R i.1 j.1 → P i j=0) ∧ P *ᵥ v=v ∧ P *ᵥ w=w ∧
      (∑ i, ∑ j, ‖P i j‖^2)≤2*(ℓ:ℝ) := by
  classical
  let J (b : Fin ℓ) := AllowedBlockSites W R b
  have h (b : Fin ℓ) := exists_projection_fixes_two (fun j : J b ↦ v j.val) (fun j : J b ↦ w j.val)
  choose Q hQv hQw hQnorm using h
  let P : BandMatrix W ℓ := fun i j ↦ if h : R i.1 j.1 then Q i.1 ⟨i,hR _⟩ ⟨j,h⟩ else 0
  have hSupport (i j : Site W ℓ) (h : ¬R i.1 j.1) : P i j=0 := by simp [P,h]
  have hSum {E : Type} [AddCommMonoid E] (i : Site W ℓ) (g : ℂ → ℂ → E)
      (u : BandVector W ℓ) (hg : ∀ x, g 0 x=0) :
      (∑ j, g (P i j) (u j))=∑ j : J i.1, g (Q i.1 ⟨i,hR _⟩ j) (u j.val) := by
    let f (j : Site W ℓ) := g (P i j) (u j)
    let t := Finset.univ.filter (fun j : Site W ℓ ↦ R i.1 j.1)
    have ht : (∑ j ∈ t, f j)=∑ j : J i.1, f j.val := by
      symm
      change (∑ j : {j : Site W ℓ // R i.1 j.1}, f j.val)=_
      rw [← Finset.subtype_univ]
      exact Finset.sum_subtype_eq_sum_filter (s := Finset.univ) f
    calc
      _ = ∑ j ∈ t, f j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hn : ¬R i.1 j.1 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact (congrArg (fun x ↦ g x (u j)) (hSupport i j hn)).trans (hg _)
      _ = ∑ j : J i.1, f j.val := ht
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp [f,P,j.property]
  have hFix (u : BandVector W ℓ)
      (hu : ∀ b, Q b *ᵥ (fun j : J b ↦ u j.val)=(fun j ↦ u j.val)) : P *ᵥ u=u := by
    funext i
    change (∑ j, P i j*u j)=u i
    calc
      _ = ∑ j : J i.1, Q i.1 ⟨i,hR _⟩ j*u j.val := hSum (E := ℂ) i (fun x y ↦ x*y) u zero_mul
      _ = _ := congrFun (hu i.1) ⟨i,hR _⟩
  have hRow (i : Site W ℓ) :
      (∑ j, ‖P i j‖^2)=∑ j : J i.1, ‖Q i.1 ⟨i,hR _⟩ j‖^2 :=
    hSum (E := ℝ) i (fun x _ ↦ ‖x‖^2) 0 (fun _ ↦ by
      change ‖(0:ℂ)‖^(2:ℕ)=0
      simp)
  refine ⟨P,hSupport,hFix v hQv,hFix w hQw,?_⟩
  simp_rw [hRow]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ b : Fin ℓ, (2:ℝ) := by
      apply Finset.sum_le_sum
      intro b _
      let E : Fin W ↪ J b :=
        ⟨fun a ↦ ⟨(b,a),hR b⟩, fun _ _ he ↦ congrArg (fun j : J b ↦ j.val.2) he⟩
      let F (a : J b) := ∑ j : J b, ‖Q b a j‖^2
      have hF (a : J b) : 0≤F a := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
      change (∑ a, F (E a))≤2
      rw [← Finset.sum_map Finset.univ E F]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ ↦ hF a)).trans (hQnorm b)
    _ = _ := by simp [mul_comm,nsmul_eq_mul]

theorem differentEigenvalues_no_proportional_blockRestrictions
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hR : ∀ b, R b b)
    (A : BandMatrix W ℓ) (hA : ∀ i j, ¬R i.1 j.1 → A i j=0)
    (v w : BandVector W ℓ) (z t : ℂ) (hzt : z≠t) (hv : A *ᵥ v=z • v) (hw : A *ᵥ w=t • w)
    (i : Site W ℓ) (hi : w i≠0) :
    ¬ ∃ c : ℂ, ∀ j : AllowedBlockSites W R i.1, w j.val=c*v j.val := by
  rintro ⟨c,hc⟩
  have hi' : w i=c*v i := hc ⟨i,hR _⟩
  have heq : (A *ᵥ w) i=c*(A *ᵥ v) i := by
    change (∑ j, A i j*w j)=c*(∑ j, A i j*v j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : R i.1 j.1
    · rw [hc ⟨j,hj⟩]; ring
    · simp [hA i j hj]
  rw [hv,hw] at heq
  change t*w i=c*(z*v i) at heq
  apply hzt
  exact (mul_right_cancel₀ hi (calc
    z*w i=z*(c*v i) := by rw [hi']
    _ = c*(z*v i) := by ring
    _ = t*w i := heq.symm))

theorem supportedTranslation_moves_eigenvalue (A P : BandMatrix W ℓ) (v : BandVector W ℓ)
    (z ζ : ℂ) (hA : A *ᵥ v=z • v) (hP : P *ᵥ v=v) :
    (A+ζ • P) *ᵥ v=(z+ζ) • v := by
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,hA,hP,add_smul]

end NHBandPoisson
