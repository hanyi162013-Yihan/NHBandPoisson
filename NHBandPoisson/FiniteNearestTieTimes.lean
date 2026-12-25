module

public import NHBandPoisson.PoissonNearestAtomDistanceMonotonicity

/-! A finite spectrum has only finitely many nearest ties on the real
line when the initial distances are distinct. A grid edge with distinct
strict winners contains a tie, and an edge with the same winner has none. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def nearestTieTimes {I : Type*} (x : I → ℂ) : Set ℝ :=
  {t | ∃ i j : I, i ≠ j ∧ (∀ k : I, dist (x i) (t : ℂ) ≤ dist (x k) (t : ℂ)) ∧
    dist (x i) (t : ℂ) = dist (x j) (t : ℂ)}

def strictNearestAt {I : Type*} (x : I → ℂ) (i : I) (t : ℝ) : Prop :=
  ∀ j : I, j ≠ i → dist (x i) (t : ℂ) < dist (x j) (t : ℂ)

private theorem dist_sq_diff_affine (x y : ℂ) (t : ℝ) :
    dist x (t : ℂ)^2 - dist y (t : ℂ)^2 =
      (1-t)*(dist x 0^2-dist y 0^2)+t*(dist x (1 : ℂ)^2-dist y (1 : ℂ)^2) := by
  simpa only [one_mul, Complex.ofReal_one] using
    PlanarPoissonSample.dist_sq_difference_affine_on_real_line x y t 1

theorem dist_sq_diff_affine_on_interval (x y : ℂ) (a b t : ℝ) :
    (b-a)*(dist x (t : ℂ)^2-dist y (t : ℂ)^2) =
      (b-t)*(dist x (a : ℂ)^2-dist y (a : ℂ)^2) +
      (t-a)*(dist x (b : ℂ)^2-dist y (b : ℂ)^2) := by
  linear_combination (b-a)*dist_sq_diff_affine x y t -
    (b-t)*dist_sq_diff_affine x y a - (t-a)*dist_sq_diff_affine x y b

theorem equalDistanceTimes_subsingleton {x y : ℂ}
    (h₀ : dist x 0 ≠ dist y 0) :
    {t : ℝ | dist x (t : ℂ) = dist y (t : ℂ)}.Subsingleton := by
  intro a ha b hb
  change dist x (a : ℂ) = dist y (a : ℂ) at ha
  change dist x (b : ℂ) = dist y (b : ℂ) at hb
  by_contra hNe
  have hA := dist_sq_diff_affine x y a
  have hB := dist_sq_diff_affine x y b
  rw [ha, sub_self] at hA
  rw [hb, sub_self] at hB
  let u := dist x 0 ^ 2 - dist y 0 ^ 2
  let v := dist x 1 ^ 2 - dist y 1 ^ 2
  have hUne : u ≠ 0 := fun h ↦ h₀
    ((pow_left_inj₀ dist_nonneg dist_nonneg (by decide : (2 : ℕ) ≠ 0)).mp (sub_eq_zero.mp h))
  have hE : (b-a)*(v-u) = 0 := by dsimp [u,v]; linear_combination hA - hB
  have hVU := (mul_eq_zero.mp hE).resolve_left (sub_ne_zero.mpr (Ne.symm (show a ≠ b from hNe)))
  change 0 = (1-a)*u+a*v at hA
  rw [sub_eq_zero.mp hVU] at hA
  exact hUne (by linarith only [hA])

theorem nearestTieTimes_finite_of_injective {I : Type*} [Finite I] (x : I → ℂ)
    (hX : Injective (fun i ↦ dist (x i) (0 : ℂ))) : (nearestTieTimes x).Finite := by
  let D (i j : I) := {t : ℝ | i ≠ j ∧ dist (x i) (t : ℂ) = dist (x j) (t : ℂ)}
  have hD (i j : I) : (D i j).Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    have ha' : i ≠ j ∧ dist (x i) (a : ℂ) = dist (x j) (a : ℂ) := ha
    have hb' : i ≠ j ∧ dist (x i) (b : ℂ) = dist (x j) (b : ℂ) := hb
    exact equalDistanceTimes_subsingleton (fun h ↦ ha'.1 (hX h)) ha'.2 hb'.2
  refine (finite_iUnion fun i ↦ finite_iUnion (hD i)).subset ?_
  rintro t ⟨i,j,hn,_,he⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hn,he⟩⟩

theorem strictNearestAt_of_same_endpoint {I : Type*} {x : I → ℂ} {i : I} {a b t : ℝ}
    (ha : strictNearestAt x i a) (hb : strictNearestAt x i b) (ht : t ∈ Icc a b) :
    strictNearestAt x i t := by
  by_cases h : t = b
  · simpa only [h] using hb
  have htb : t < b := lt_of_le_of_ne ht.2 h
  have hab : a < b := ht.1.trans_lt htb
  intro j hji
  have hA := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (ha j hji))
  have hB := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (hb j hji))
  have hP : (b-a)*(dist (x i) (t : ℂ)^2 - dist (x j) (t : ℂ)^2) < 0 := by
    rw [dist_sq_diff_affine_on_interval (x i) (x j) a b t]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr htb) hA)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) hB.le)
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    (sub_neg.mp (neg_of_mul_neg_right hP (sub_nonneg.mpr hab.le)))

theorem not_mem_nearestTieTimes_of_strictNearestAt {I : Type*} {x : I → ℂ} {i : I} {t : ℝ}
    (hi : strictNearestAt x i t) : t ∉ nearestTieTimes x := by
  rintro ⟨j,k,hjk,hMin,hTie⟩
  have he : j = i := by
    by_contra h
    exact (hi j h).not_ge (hMin i)
  exact (hi k (he ▸ hjk.symm)).ne (he ▸ hTie)

theorem isOpen_strictNearestAt {I : Type*} [Finite I] (x : I → ℂ) (i : I) :
    IsOpen {t | strictNearestAt x i t} := by
  have he : {t | strictNearestAt x i t} =
      ⋂ j : {j : I // j ≠ i}, {t : ℝ | dist (x i) (t : ℂ) < dist (x j) (t : ℂ)} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, strictNearestAt]
  rw [he]
  exact isOpen_iInter_of_finite (fun j ↦
    isOpen_lt (continuous_const.dist Complex.continuous_ofReal) (continuous_const.dist Complex.continuous_ofReal))

private theorem exists_strictNearestAt_right {I : Type*} [Finite I] {x : I → ℂ} {i : I} {a b : ℝ}
    (hab : a < b) (h : strictNearestAt x i a) :
    ∃ c ∈ Ioo a b, strictNearestAt x i c := by
  have hOpen : ∀ᶠ t in 𝓝[>] a, strictNearestAt x i t :=
    nhdsWithin_le_nhds ((isOpen_strictNearestAt x i).mem_nhds h)
  have hLeft : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  have hRight : ∀ᶠ t in 𝓝[>] a, t < b := nhdsWithin_le_nhds (Iio_mem_nhds hab)
  obtain ⟨t,ht,hW⟩ := ((hLeft.and hRight).and hOpen).exists
  exact ⟨t,ht,hW⟩

theorem nearestTieTimes_inter_Ioo_nonempty_iff {I : Type*} [Finite I] {x : I → ℂ}
    {a b : ℝ} (hab : a < b) {i j : I} (hi : strictNearestAt x i a) (hj : strictNearestAt x j b) :
    (nearestTieTimes x ∩ Ioo a b).Nonempty ↔ i ≠ j := by
  constructor
  · rintro ⟨t,ht,ht'⟩ rfl
    exact not_mem_nearestTieTimes_of_strictNearestAt
      (strictNearestAt_of_same_endpoint hi hj (Ioo_subset_Icc_self ht')) ht
  · intro hNe
    let E := Icc a b ∩ {t : ℝ | ∀ k : I, dist (x i) (t : ℂ) ≤ dist (x k) (t : ℂ)}
    have hMin {t : ℝ} (ht : strictNearestAt x i t) (k : I) :
        dist (x i) (t : ℂ) ≤ dist (x k) (t : ℂ) := by
      by_cases he : k = i
      · rw [he]
      · exact (ht k he).le
    have hE : IsClosed E := by
      have hEq : {t : ℝ | ∀ k : I, dist (x i) (t : ℂ) ≤ dist (x k) (t : ℂ)} =
          ⋂ k : I, {t : ℝ | dist (x i) (t : ℂ) ≤ dist (x k) (t : ℂ)} := by
        ext t
        simp only [mem_ofPred_eq,mem_iInter]
      rw [show E = Icc a b ∩ _ from rfl,hEq]
      exact isClosed_Icc.inter <| isClosed_iInter fun k ↦
        isClosed_le (continuous_const.dist Complex.continuous_ofReal) (continuous_const.dist Complex.continuous_ofReal)
    have ha : a ∈ E := ⟨⟨le_rfl,hab.le⟩,hMin hi⟩
    have hBd : BddAbove E := ⟨b,fun _ ht ↦ ht.1.2⟩
    let c := sSup E
    have hc : c ∈ E := hE.csSup_mem ⟨a,ha⟩ hBd
    have hcb : c < b := by
      apply lt_of_le_of_ne hc.1.2
      intro he
      exact (hj i hNe).not_ge (he ▸ hc.2 j)
    obtain ⟨d,hd,hDw⟩ := exists_strictNearestAt_right hab hi
    have hAc : a < c := hd.1.trans_le (le_csSup hBd ⟨Ioo_subset_Icc_self hd,hMin hDw⟩)
    have hNot : ¬ strictNearestAt x i c := by
      intro hCW
      obtain ⟨e,he,hEw⟩ := exists_strictNearestAt_right hcb hCW
      exact he.1.not_ge (le_csSup hBd ⟨⟨hAc.le.trans he.1.le,he.2.le⟩,hMin hEw⟩)
    have hFind : ∃ k : I, k ≠ i ∧ dist (x k) (c : ℂ) ≤ dist (x i) (c : ℂ) := by
      simpa only [strictNearestAt,not_forall,not_imp,not_lt,exists_prop] using hNot
    obtain ⟨k,hki,hLe⟩ := hFind
    exact ⟨c,⟨i,k,hki.symm,hc.2,le_antisymm (hc.2 k) hLe⟩,hAc,hcb⟩

end NHBandPoisson
