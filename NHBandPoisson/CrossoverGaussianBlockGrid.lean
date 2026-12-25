module

public import NHBandPoisson.CyclicGaussianBridgeCoupling
public import NHBandPoisson.CrossoverWickBlockingLimit
public import Mathlib.Algebra.Order.Floor.Semifield

/-! Complete innovation blocks can be grouped using any finite
time grid. The length of each group has the prescribed
asymptotic proportion of the full innovation sequence. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def crossoverBlockGridIndex (L d : ℕ) (t : unitInterval) : ℕ :=
  ⌊(L:ℝ)*(t:ℝ)/(d:ℝ)⌋₊

theorem crossoverBlockGridIndex_mono (L d : ℕ) : Monotone (crossoverBlockGridIndex L d) := by
  intro s t hst
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (s:ℝ)≤(t:ℝ) from hst) (Nat.cast_nonneg L)) (Nat.cast_nonneg d))

theorem crossoverBlockGridIndex_zero (L d : ℕ) : crossoverBlockGridIndex L d 0=0 := by
  simp [crossoverBlockGridIndex]

theorem crossoverBlockGridIndex_one (L d : ℕ) : crossoverBlockGridIndex L d 1=L/d := by
  simp [crossoverBlockGridIndex,Nat.floor_div_natCast]

theorem crossoverBlockGridIndex_bounds (L : ℕ) {d : ℕ} (hd : 0<d) (t : unitInterval) :
    ((d*crossoverBlockGridIndex L d t:ℕ):ℝ)≤(L:ℝ)*(t:ℝ) ∧
      (L:ℝ)*(t:ℝ)<((d*crossoverBlockGridIndex L d t:ℕ):ℝ)+(d:ℝ) := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  let x := (L:ℝ)*(t:ℝ)/(d:ℝ)
  have hx : 0≤x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) t.property.1) hd'.le
  have h₁ := (le_div_iff₀ hd').mp (Nat.floor_le hx)
  have h₂ := (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one x)
  simp only [Nat.cast_mul]
  refine ⟨by simpa only [crossoverBlockGridIndex,x,mul_comm] using h₁,?_⟩
  change (L:ℝ)*(t:ℝ)<((crossoverBlockGridIndex L d t:ℝ)+1)*(d:ℝ) at h₂
  rwa [add_mul,one_mul,mul_comm (crossoverBlockGridIndex L d t:ℝ)] at h₂

theorem tendsto_crossoverBlockGridIndex_div_length {d : ℕ} (hd : 0<d) (t : unitInterval)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ (crossoverBlockGridIndex (L n) d t:ℝ)/(L n:ℝ))
      atTop (𝓝 ((t:ℝ)/(d:ℝ))) := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hCast : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hInv : Tendsto (fun n ↦ (L n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hCast
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hCast.eventually_gt_atTop 0,hInv.eventually_lt_const hε] with n hn hIn
  let b := (crossoverBlockGridIndex (L n) d t:ℝ)
  let s := (t:ℝ)/(d:ℝ)
  let a := (L n:ℝ)
  have hx : 0≤a*s := mul_nonneg hn.le (div_nonneg t.property.1 hd'.le)
  have hb : b=⌊a*s⌋₊ := by
    unfold b crossoverBlockGridIndex a s
    rw [mul_div_assoc]
  have hLower : b≤a*s := by rw [hb]; exact Nat.floor_le hx
  have hUpper : a*s<b+1 := by rw [hb]; exact Nat.lt_floor_add_one _
  have hbs : b/a≤s := (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hLower)
  change dist (b/a) s<ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hbs),neg_sub]
  have h : s-b/a<a⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ hn).mpr
    rw [sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith only [hUpper]
  exact h.trans hIn

def crossoverBlockGridIntervalStart {r : ℕ} (L d : ℕ) (t : Fin (r+1) → unitInterval)
    (i : Fin r) : ℕ :=
  crossoverBlockGridIndex L d (t i.castSucc)

def crossoverBlockGridIntervalLength {r : ℕ} (L d : ℕ) (t : Fin (r+1) → unitInterval)
    (i : Fin r) : ℕ :=
  crossoverBlockGridIndex L d (t i.succ)-crossoverBlockGridIntervalStart L d t i

theorem crossoverBlockGridIntervalStart_add_length {r : ℕ} (L d : ℕ)
    (t : Fin (r+1) → unitInterval) (ht : Monotone t) (i : Fin r) :
    crossoverBlockGridIntervalStart L d t i+crossoverBlockGridIntervalLength L d t i =
      crossoverBlockGridIndex L d (t i.succ) := by
  unfold crossoverBlockGridIntervalLength crossoverBlockGridIntervalStart
  exact Nat.add_sub_of_le ((crossoverBlockGridIndex_mono L d).comp ht (by exact Nat.le_succ _))

theorem injective_crossoverBlockGridIntervals {r : ℕ} (L d : ℕ)
    (t : Fin (r+1) → unitInterval) (ht : Monotone t) :
    Function.Injective (fun p : (i : Fin r) × Fin (crossoverBlockGridIntervalLength L d t i) ↦
      crossoverBlockGridIntervalStart L d t p.1+p.2.val) := by
  intro p q hpq
  have hShift (i j : Fin r) (hij : i<j) :
      crossoverBlockGridIntervalStart L d t i+crossoverBlockGridIntervalLength L d t i≤
        crossoverBlockGridIntervalStart L d t j := by
    rw [crossoverBlockGridIntervalStart_add_length L d t ht]
    exact (crossoverBlockGridIndex_mono L d).comp ht (show i.succ≤j.castSucc from hij)
  have hlt (p q : (i : Fin r) × Fin (crossoverBlockGridIntervalLength L d t i)) (h : p.1<q.1) :
      crossoverBlockGridIntervalStart L d t p.1+p.2.val<
        crossoverBlockGridIntervalStart L d t q.1+q.2.val := by
    have h₁ := hShift p.1 q.1 h
    have h₂ := p.2.isLt
    omega
  have he : p.1=q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact ((hlt p q h).ne hpq).elim
    · exact h
    · exact ((hlt q p h).ne hpq.symm).elim
  rcases p with ⟨i,p⟩
  rcases q with ⟨j,q⟩
  dsimp only at he
  subst j
  have h : p=q := Fin.ext (Nat.add_left_cancel hpq)
  simp only [h]

theorem tendsto_crossoverBlockGridIntervalLength_div_length {r d : ℕ} (hd : 0<d)
    (t : Fin (r+1) → unitInterval) (ht : Monotone t)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (i : Fin r) :
    Tendsto (fun n ↦ (crossoverBlockGridIntervalLength (L n) d t i:ℝ)/(L n:ℝ))
      atTop (𝓝 (((t i.succ:ℝ)-(t i.castSucc:ℝ))/(d:ℝ))) := by
  have h := (tendsto_crossoverBlockGridIndex_div_length hd (t i.succ) L hL).sub
    (tendsto_crossoverBlockGridIndex_div_length hd (t i.castSucc) L hL)
  rw [← sub_div] at h
  refine h.congr fun n ↦ ?_
  have hle : crossoverBlockGridIndex (L n) d (t i.castSucc)≤crossoverBlockGridIndex (L n) d (t i.succ) :=
    (crossoverBlockGridIndex_mono (L n) d).comp ht (show i.castSucc ≤ i.succ from Nat.le_succ _)
  rw [crossoverBlockGridIntervalLength,crossoverBlockGridIntervalStart,Nat.cast_sub hle,sub_div]

theorem tendsto_crossoverBlockGridIntervalLength {r d : ℕ} (hd : 0<d)
    (t : Fin (r+1) → unitInterval) (ht : StrictMono t)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (i : Fin r) :
    Tendsto (fun n ↦ crossoverBlockGridIntervalLength (L n) d t i) atTop atTop := by
  let s := ((t i.succ:ℝ)-(t i.castSucc:ℝ))/(d:ℝ)
  have hs : 0<s := div_pos
    (sub_pos.mpr (show t i.castSucc<t i.succ from ht (show i.castSucc < i.succ from Nat.lt_succ_self _)))
    (Nat.cast_pos.mpr hd)
  have hN := tendsto_crossoverBlockGridIntervalLength_div_length hd t ht.monotone L hL i
  change Tendsto _ atTop (𝓝 s) at hN
  have hCast : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  apply tendsto_atTop.2
  intro k
  filter_upwards [hN.eventually (Ioi_mem_nhds (half_lt_self hs)),hCast.eventually_ge_atTop (2*(k:ℝ)/s),
    hCast.eventually_gt_atTop 0] with n hn hK ha
  have hM := (lt_div_iff₀ ha).mp hn
  have hR := (div_le_iff₀ hs).mp hK
  exact_mod_cast (show (k:ℝ)≤(crossoverBlockGridIntervalLength (L n) d t i:ℝ) by nlinarith only [hM,hR])

theorem sum_crossoverBlockGridIntervals_prefix {r : ℕ} (L d : ℕ)
    (t : Fin (r+1) → unitInterval) (ht : Monotone t) (h₀ : t 0=0)
    {M : Type*} [AddCommGroup M] (f : ℕ → M) (j : Fin (r+1)) :
    (∑ i : Fin r, if i.val<j.val then
      (∑ k ∈ Finset.range (crossoverBlockGridIntervalLength L d t i),
        f (crossoverBlockGridIntervalStart L d t i+k)) else 0) =
      ∑ k ∈ Finset.range (crossoverBlockGridIndex L d (t j)),f k := by
  let a (i : ℕ) := if h : i<r+1 then crossoverBlockGridIndex L d (t ⟨i,h⟩) else 0
  let G (i : ℕ) := ∑ k ∈ Finset.range (a i), f k
  have hA (i : Fin (r+1)) : a i.val=crossoverBlockGridIndex L d (t i) := by
    unfold a
    rw [dite_eq_left i.isLt]
  have hDiff (i : Fin r) :
      (∑ k ∈ Finset.range (crossoverBlockGridIntervalLength L d t i),
        f (crossoverBlockGridIntervalStart L d t i+k))=G (i.val+1)-G i.val := by
    unfold G
    rw [show a (i.val+1)=crossoverBlockGridIndex L d (t i.succ) from hA i.succ,
      show a i.val=crossoverBlockGridIntervalStart L d t i from hA i.castSucc,
      ← crossoverBlockGridIntervalStart_add_length L d t ht i,Finset.sum_range_add]
    abel
  simp_rw [hDiff]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i<j.val then G (i+1)-G i else 0)]
  have he : ((Finset.range r).filter fun i ↦ i<j.val)=Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    have hj := j.isLt
    omega
  rw [← Finset.sum_filter,he,Finset.sum_range_sub]
  have hG₀ : G 0=0 := by
    unfold G
    rw [show a 0=crossoverBlockGridIndex L d (t 0) from hA 0,h₀,crossoverBlockGridIndex_zero,
      Finset.range_zero,Finset.sum_empty]
  rw [hG₀,sub_zero]
  unfold G
  rw [hA]

theorem sum_crossoverBlockGridIntervals {r : ℕ} (L d : ℕ)
    (t : Fin (r+1) → unitInterval) (ht : Monotone t) (h₀ : t 0=0) (h₁ : t (Fin.last r)=1)
    {M : Type*} [AddCommGroup M] (f : ℕ → M) :
    (∑ i : Fin r, ∑ k ∈ Finset.range (crossoverBlockGridIntervalLength L d t i),
        f (crossoverBlockGridIntervalStart L d t i+k)) =
      ∑ k ∈ Finset.range (L/d),f k := by
  simpa only [Fin.val_last,Fin.isLt,ite_true,h₁,crossoverBlockGridIndex_one] using
    sum_crossoverBlockGridIntervals_prefix L d t ht h₀ f (Fin.last r)

end NHBandPoisson
