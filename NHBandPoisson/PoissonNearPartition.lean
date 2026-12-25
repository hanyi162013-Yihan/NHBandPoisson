module

public import NHBandPoisson.PoissonFullRangeScale
public import NHBandPoisson.LengthControlledPartition

/-! Section 7.3, Steps 1–3. On the range (6.3) the parameter b is √h,
the number of blocks in a piece is between ⌊W b⌋ and 2⌊W b⌋, and the
collar depth is ⌈W √b⌉. All estimates include the integer rounding. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def poissonNearBlocks (W L : ℕ) : ℕ := ⌊(W:ℝ)*poissonAspectRoot W L⌋₊

def poissonCoreDepth (W L : ℕ) : ℕ := ⌈(W:ℝ)*Real.sqrt (poissonAspectRoot W L)⌉₊

theorem poissonCoreDepth_ge {W : ℕ} (hW : 1≤W) (L : ℕ) :
    Real.sqrt (poissonAspectRoot W L) ≤ (poissonCoreDepth W L:ℝ)/W := by
  have hw : (0:ℝ)<W := by exact_mod_cast (show 0<W from hW)
  rw [le_div_iff₀ hw,mul_comm]
  exact Nat.le_ceil _

theorem poissonNearBlocks_bounds {W L : ℕ} (hW : 1≤W)
    (hb : 2≤poissonAspectRoot W L) (hNear : poissonAspectRoot W L^3≤(W:ℝ)) :
    W≤poissonNearBlocks W L ∧ poissonNearBlocks W L≤L ∧ L≤W^2 ∧ 2*poissonNearBlocks W L≤W^2 := by
  let b := poissonAspectRoot W L
  have h₁ : 1≤b := le_trans (by norm_num) hb
  have h₀ : 0≤b := zero_le_one.trans h₁
  have hw : (0:ℝ)<W := by exact_mod_cast (show 0<W from hW)
  have hsq : b^2≤(W:ℝ) := (pow_le_pow_right₀ h₁ (by decide : 2≤3)).trans hNear
  have hl : (W:ℝ)*b^2=(L:ℝ) := by
    unfold b
    rw [poissonAspectRoot_sq hW,mul_div_cancel₀ _ hw.ne']
  have hk : (poissonNearBlocks W L:ℝ)≤(W:ℝ)*b := Nat.floor_le (mul_nonneg hw.le h₀)
  refine ⟨Nat.le_floor (le_mul_of_one_le_right hw.le h₁),?_,?_,?_⟩
  · have h := hk.trans ((mul_le_mul_of_nonneg_left (show b≤b^2 by nlinarith) hw.le).trans_eq hl)
    exact_mod_cast h
  · have h : (L:ℝ)≤(W:ℝ)^2 := by rw [← hl,sq (W:ℝ)]; exact mul_le_mul_of_nonneg_left hsq hw.le
    exact_mod_cast h
  · have htwo : 2*b≤(W:ℝ) := le_trans (by change 2*b≤b^2; change 2≤b at hb; nlinarith) hsq
    have h : 2*(poissonNearBlocks W L:ℝ)≤(W:ℝ)^2 := by
      calc
        _ ≤ 2*((W:ℝ)*b) := by gcongr
        _ = (W:ℝ)*(2*b) := by ring
        _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left htwo hw.le
    exact_mod_cast h

theorem poissonNear_rim_fraction {W L n : ℕ} (hW : 1≤W)
    (hb : 2≤poissonAspectRoot W L) (hn : poissonNearBlocks W L≤n) :
    6*(poissonCoreDepth W L:ℝ)/(n:ℝ) ≤ 24/Real.sqrt (poissonAspectRoot W L) := by
  let b := poissonAspectRoot W L
  change 2≤b at hb
  have hb₀ : 0<b := by linarith
  have ht := Real.sqrt_pos_of_pos hb₀
  have ht₁ : 1≤Real.sqrt b := by simpa using Real.sqrt_le_sqrt (show 1≤b by linarith)
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hw₀ : (0:ℝ)<W := zero_lt_one.trans_le hw
  have hwb : 2≤(W:ℝ)*b := hb.trans (le_mul_of_one_le_left hb₀.le hw)
  have hfloor : (W:ℝ)*b<(n:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le
    (add_le_add_left (show (poissonNearBlocks W L:ℝ)≤n by exact_mod_cast hn) _)
  have hn₀ : (0:ℝ)<n := by linarith
  have hceil : (poissonCoreDepth W L:ℝ)<(W:ℝ)*Real.sqrt b+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hd : (poissonCoreDepth W L:ℝ)≤2*((W:ℝ)*Real.sqrt b) := by
    linarith [one_le_mul_of_one_le_of_one_le hw ht₁]
  apply (div_le_div_iff₀ hn₀ ht).mpr
  calc
    _ ≤ 6*(2*((W:ℝ)*Real.sqrt b))*Real.sqrt b := by gcongr
    _ = 12*((W:ℝ)*b) := by linear_combination 12*(W:ℝ)*Real.sq_sqrt hb₀.le
    _ ≤ _ := by linarith

theorem poissonNear_site_fraction {W L n : ℕ} (hW : 1≤W)
    (hb : 2≤poissonAspectRoot W L) (hn : n≤2*poissonNearBlocks W L) :
    ((W*n:ℕ):ℝ)/((W*L:ℕ):ℝ)≤2/poissonAspectRoot W L := by
  let b := poissonAspectRoot W L
  have hb₀ : 0<b := lt_of_lt_of_le zero_lt_two hb
  have hw : (0:ℝ)<W := by exact_mod_cast (show 0<W from hW)
  have hk : (poissonNearBlocks W L:ℝ)≤(W:ℝ)*b := Nat.floor_le (by positivity)
  have hn' : (n:ℝ)≤2*((W:ℝ)*b) := le_trans (by exact_mod_cast hn :
    (n:ℝ)≤2*(poissonNearBlocks W L:ℝ)) (by gcongr)
  rw [poissonAspectRoot_dimension hW L,Nat.cast_mul]
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hw) (sq_pos_of_pos hb₀)) hb₀).mpr
  calc
    _ ≤ (W:ℝ)*(2*((W:ℝ)*b))*b := by gcongr
    _ = 2*((W:ℝ)^2*b^2) := by ring

/-- The single partition used for all test disks. Each leaf is in the
first range of Lemma 6.2. Both the collar fraction and the relative
number of sites have bounds independent of the leaf. -/
theorem exists_poissonNearPartition {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)) :
    ∃ P : ∀ n,OpenPathPartition (L n), ∀ᶠ n in atTop,
      let b := poissonAspectRoot (W n) (L n)
      let k := poissonNearBlocks (W n) (L n)
      W n≤k ∧ L n≤W n^2 ∧ (P n).minimumLength k ∧
      ∀ i : (P n).Leaf,let l := (P n).leafLength i
      k≤l ∧ l<2*k ∧ l≤W n^2 ∧
      ((W n*l:ℕ):ℝ)/((W n*L n:ℕ):ℝ)≤2/b ∧
      6*(poissonCoreDepth (W n) (L n):ℝ)/(l:ℝ)≤24/Real.sqrt b := by
  classical
  let k n := poissonNearBlocks (W n) (L n)
  have hP n : ∃ P : OpenPathPartition (L n), 2≤poissonAspectRoot (W n) (L n) →
      P.minimumLength (k n) ∧ ∀ i : P.Leaf,P.leafLength i<2*k n := by
    by_cases he : 2≤poissonAspectRoot (W n) (L n)
    · obtain ⟨hk,hL,_⟩ := poissonNearBlocks_bounds (hW n) he (hNear n)
      obtain ⟨P,hm,hmax,_⟩ := OpenPathPartition.exists_lengthControlledPartition
        ((show 0<W n from hW n).trans_le hk) hL
      exact ⟨P,fun _ ↦ ⟨hm,hmax⟩⟩
    · exact ⟨.single _,fun h ↦ (he h).elim⟩
  choose P hP using hP
  refine ⟨P,?_⟩
  filter_upwards [hb.eventually_ge_atTop 2] with n hn
  obtain ⟨hk,_,hl,hu⟩ := poissonNearBlocks_bounds (hW n) hn (hNear n)
  obtain ⟨hm,hmax⟩ := hP n hn
  refine ⟨hk,hl,hm,fun i ↦ ?_⟩
  have hi := (P n).leafLength_ge_of_minimumLength hm i
  exact ⟨hi,hmax i,(hmax i).le.trans hu,poissonNear_site_fraction (hW n) hn (hmax i).le,
    poissonNear_rim_fraction (hW n) hn hi⟩

end NHBandPoisson
