module

public import NHBandPoisson.ProfileAnnulusCounting
public import NHBandPoisson.OpenSpatialDecay

/-! Restrict cyclic cutoffs from a circle of twice the length. Both
distances between embedded vertices and the retained edge increments
are exactly the ordinary path quantities. -/

@[expose] public section

open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

abbrev OpenCutoffCircle (n : ℕ) := Fin (n+n+2)

def openCutoffEmbedding (n : ℕ) : Fin (n+1) ↪ OpenCutoffCircle n :=
  Fin.castLEEmb (by omega)

theorem cyclicBlockDistance_openCutoffEmbedding {n : ℕ} (i j : Fin (n+1)) :
    cyclicBlockDistance (openCutoffEmbedding n i) (openCutoffEmbedding n j) = openBlockDistance i j := by
  wlog h : i.val ≤ j.val generalizing i j
  · rw [cyclicBlockDistance_comm,openBlockDistance_comm]
    exact this j i (by omega)
  let e := openCutoffEmbedding n
  let f := ZMod.finEquiv (n+n+2)
  have hi : (f (e i)).val=i.val := rfl
  have hj : (f (e j)).val=j.val := rfl
  have hv : (f (e j-e i)).val=j.val-i.val := by
    rw [map_sub,ZMod.val_sub (by rw [hi,hj]; exact h),hi,hj]
  unfold cyclicBlockDistance openBlockDistance
  change (f (e j-e i)).valMinAbs.natAbs=_
  rw [ZMod.valMinAbs_natAbs_eq_min,hv,min_eq_left]
  · omega
  · have hJ := j.isLt
    omega

theorem openCutoffEmbedding_succ {n : ℕ} (i : Fin n) :
    finRotate (n+n+2) (openCutoffEmbedding n i.castSucc) = openCutoffEmbedding n i.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  · rfl
  · intro h
    have he := congrArg Fin.val h
    change i.val=n+n+1 at he
    have hi := i.isLt
    omega

theorem openCutoffEnergy_le {n : ℕ} (h : OpenCutoffCircle n → ℝ) :
    ∑ i : Fin n, (h (openCutoffEmbedding n i.succ)-h (openCutoffEmbedding n i.castSucc))^2 ≤
      ∑ j, (h (finRotate (n+n+2) j)-h j)^2 := by
  let e : Fin n ↪ OpenCutoffCircle n := Fin.castSuccEmb.trans (openCutoffEmbedding n)
  let g (j : OpenCutoffCircle n) := (h (finRotate (n+n+2) j)-h j)^2
  calc
    _ = ∑ i : Fin n, g (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [g,e,Function.Embedding.trans_apply,Fin.castSuccEmb_apply,openCutoffEmbedding_succ]
    _ = ∑ j ∈ Finset.univ.map e, g j := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ sq_nonneg _

/-- Pull a family of cyclic sets back to ordinary path vertices. -/
def openCutoffPreimage {n : ℕ} (S : Finset (OpenCutoffCircle n)) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i ↦ openCutoffEmbedding n i ∈ S)

theorem mem_openCutoffPreimage {n : ℕ} {S : Finset (OpenCutoffCircle n)} {i : Fin (n+1)} :
    i ∈ openCutoffPreimage S ↔ openCutoffEmbedding n i ∈ S := by
  simp [openCutoffPreimage]

def openProfileAnnulusPairs (n r : ℕ) : Finset (Fin (n+1) × Fin (n+1)) :=
  Finset.univ.filter (fun p ↦ 4*r≤openBlockDistance p.1 p.2 ∧ openBlockDistance p.1 p.2<8*r)

noncomputable def openProfileAnnulusMass {n : ℕ} (x : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ p ∈ openProfileAnnulusPairs n r,profilePairWeight x p

theorem openProfileAnnulusMass_nonneg {n : ℕ} (x : Fin n → ℝ) (r : ℕ) :
    0≤openProfileAnnulusMass x r := Finset.sum_nonneg fun p _ ↦ profilePairWeight_nonneg x p

theorem continuous_openProfileAnnulusMass (n r : ℕ) :
    Continuous (fun x : Fin n → ℝ ↦ openProfileAnnulusMass x r) :=
  continuous_finsetSum _ fun p _ ↦ continuous_profilePairWeight p

theorem openProfileAnnulusMass_mul_le_sum_splits {n : ℕ} (x : Fin n → ℝ) {r : ℕ} (hr : r < n+n+2) :
    (r+1:ℝ)*openProfileAnnulusMass x r ≤
      ∑ c : OpenCutoffCircle n, normalizedProfileShare x (openCutoffPreimage (cyclicBlockBall c r)) *
        normalizedProfileShare x (openCutoffPreimage (cyclicCutoffBand c r)) := by
  let e := openCutoffEmbedding n
  let S (c : OpenCutoffCircle n) :=
    openCutoffPreimage (cyclicBlockBall c r) ×ˢ openCutoffPreimage (cyclicCutoffBand c r)
  let T (p : Fin (n+1) × Fin (n+1)) := Finset.univ.filter (fun c ↦ p∈S c)
  have hc (p : Fin (n+1) × Fin (n+1)) (hp : p∈openProfileAnnulusPairs n r) : r+1≤(T p).card := by
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hp).2
    have hDist : cyclicBlockDistance (e p.1) (e p.2)=openBlockDistance p.1 p.2 :=
      cyclicBlockDistance_openCutoffEmbedding p.1 p.2
    rw [← hDist] at h₁ h₂
    have hSub : cyclicBlockBall (e p.1) r ⊆ T p := by
      intro c hi
      have he : e p.1 ∈ cyclicBlockBall c r := by
        rw [mem_cyclicBlockBall,cyclicBlockDistance_comm,← mem_cyclicBlockBall]
        exact hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
        ⟨mem_openCutoffPreimage.mpr he,mem_openCutoffPreimage.mpr
          (cyclicCutoffBand_cover c (e p.1) (e p.2) r he h₁ h₂)⟩⟩
    exact (card_cyclicBlockBall_ge (e p.1) hr).trans (Finset.card_le_card hSub)
  simp_rw [normalizedProfileShare_mul_eq_pairs]
  change (r+1:ℝ)*openProfileAnnulusMass x r≤∑ c,∑ p∈S c,profilePairWeight x p
  rw [sum_over_cover_eq_weighted_counts]
  unfold openProfileAnnulusMass
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hc p hp)
    (profilePairWeight_nonneg x p)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦
        mul_nonneg (by positivity) (profilePairWeight_nonneg x p))

theorem sum_openSupport_profileShare_le {n : ℕ} (x : Fin n → ℝ) (r : ℕ) :
    (∑ c : OpenCutoffCircle n, normalizedProfileShare x (openCutoffPreimage (cyclicBlockBall c (12*r)))) ≤
      24*(r:ℝ)+1 := by
  simp_rw [normalizedProfileShare_eq_sum]
  rw [sum_over_cover_eq_weighted_counts]
  have h (i : Fin (n+1)) :
      (Finset.univ.filter (fun c : OpenCutoffCircle n ↦ i ∈ openCutoffPreimage (cyclicBlockBall c (12*r)))) =
        cyclicBlockBall (openCutoffEmbedding n i) (12*r) := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_openCutoffPreimage,mem_cyclicBlockBall]
    rw [cyclicBlockDistance_comm]
  simp_rw [h]
  calc
    _ ≤ ∑ i, (24*(r:ℝ)+1)*normalizedProfileBlockMass x i := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (normalizedProfileBlockMass_nonneg x i)
      have hc := card_cyclicBlockBall_le (openCutoffEmbedding n i) (12*r)
      have hm : (cyclicBlockBall (openCutoffEmbedding n i) (12*r)).card≤24*r+1 := by omega
      exact_mod_cast hm
    _ = _ := by rw [← Finset.mul_sum,sum_normalizedProfileBlockMass,mul_one]

end NHBandPoisson
