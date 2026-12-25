module

public import NHBandPoisson.PathLocalMinors
public import NHBandPoisson.PathPotentialCoordinate

/-! Bounds on the positive table sum in (D.2), including its endpoint
factor. These bounds use that every increment belongs to two vertices. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

def openPathSlots {n : ℕ} (b : Fin (n+1)) : Finset (Fin 3) :=
  Finset.univ.filter fun j ↦ j = 1 ∨ (j = 0 ∧ 0 < b.val) ∨ (j = 2 ∧ b.val < n)

@[simp] theorem one_mem_openPathSlots {n : ℕ} (b : Fin (n+1)) : 1 ∈ openPathSlots b := by
  simp [openPathSlots]

def openPathIncidentLog {n : ℕ} (endVertex : Fin n → Fin (n+1))
    (x : Fin n → ℝ) (b : Fin (n+1)) : ℝ :=
  ∑ i, if endVertex i = b then x i else 0

private theorem abs_openPathIncidentLog_sub_le {n : ℕ} (endVertex : Fin n → Fin (n+1))
    (x y : Fin n → ℝ) (b : Fin (n+1)) :
    |openPathIncidentLog endVertex x b - openPathIncidentLog endVertex y b| ≤
      openPathIncidentLog endVertex (fun i ↦ |x i-y i|) b := by
  unfold openPathIncidentLog
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

private theorem sum_openPathIncidentLog {n : ℕ} (endVertex : Fin n → Fin (n+1))
    (x : Fin n → ℝ) :
    (∑ b, openPathIncidentLog endVertex x b) = ∑ i, x i := by
  unfold openPathIncidentLog
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

noncomputable def openPathPrefactorMass {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.exp ((∑ i, x i) / 2) * openPathVertexRatio x (Fin.last n)

theorem openPathPrefactorMass_pos {n : ℕ} (x : Fin n → ℝ) : 0 < openPathPrefactorMass x :=
  mul_pos (Real.exp_pos _) (openPathVertexRatio_pos _ _)

theorem openPathVertexRatio_le {n : ℕ} (x y : Fin n → ℝ) (b : Fin (n+1)) :
    openPathVertexRatio x b ≤ Real.exp (∑ i, |x i-y i|) * openPathVertexRatio y b := by
  let D := ∑ i, |x i-y i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hd (i : Fin n) : |x i-y i| ≤ D :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j-y j)) (Finset.mem_univ i)
  have hL : openPathVertexLeft x b ≤ Real.exp D * openPathVertexLeft y b := by
    unfold openPathVertexLeft
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [(neg_le_abs (x i-y i)).trans (hd i)])
    · rw [mul_zero]
  have hR : openPathVertexRight x b ≤ Real.exp D * openPathVertexRight y b := by
    unfold openPathVertexRight
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [(le_abs_self (x i-y i)).trans (hd i)])
    · rw [mul_zero]
  change 1 + openPathVertexLeft x b + openPathVertexRight x b ≤
    Real.exp D * (1 + openPathVertexLeft y b + openPathVertexRight y b)
  rw [mul_add, mul_add, mul_one]
  exact add_le_add (add_le_add (Real.one_le_exp_iff.mpr hD) hL) hR

theorem openPathPrefactorMass_le {n : ℕ} (x y : Fin n → ℝ) :
    openPathPrefactorMass x ≤ Real.exp (2 * ∑ i, |x i-y i|) * openPathPrefactorMass y := by
  let D := ∑ i, |x i-y i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hs : (∑ i, x i) - (∑ i, y i) ≤ D := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ le_abs_self _
  have hE : Real.exp ((∑ i, x i)/2) ≤ Real.exp D * Real.exp ((∑ i, y i)/2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hs,hD])
  have he : Real.exp (2*D) = Real.exp D * Real.exp D := by rw [two_mul, Real.exp_add]
  change openPathPrefactorMass x ≤ Real.exp (2*D) * openPathPrefactorMass y
  unfold openPathPrefactorMass
  calc
    _ ≤ (Real.exp D * Real.exp ((∑ i, y i)/2)) *
        (Real.exp D * openPathVertexRatio y (Fin.last n)) :=
      mul_le_mul hE (openPathVertexRatio_le x y _) (openPathVertexRatio_pos _ _).le (by positivity)
    _ = _ := by rw [he]; ring

/-- The mass-dependent factor in a term of (D.2). The set of forced labels,
table, marked edge assignment, and endpoint branch fix the parameters. -/
noncomputable def openPathReferenceTerm {n : ℕ} (x : Fin n → ℝ) (q : ℝ)
    (E : Fin (n+1) → Finset (Fin 3)) (β : Fin (n+1) → ℝ) : ℝ :=
  openPathPrefactorMass x * ∏ b, maskedReferenceLocalMinor (openPathSlots b)
    (openPathIncidentLog Fin.succ x b) (openPathIncidentLog Fin.castSucc x b) (β b) q (E b)

theorem openPathReferenceTerm_pos {n : ℕ} (x : Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q)
    {E : Fin (n+1) → Finset (Fin 3)} {β : Fin (n+1) → ℝ}
    (hE : ∀ b, 1 ∉ E b) (hβ : ∀ b, 0 ≤ β b) : 0 < openPathReferenceTerm x q E β := by
  unfold openPathReferenceTerm
  exact mul_pos (openPathPrefactorMass_pos x) (Finset.prod_pos fun b _ ↦
    maskedReferenceLocalMinor_pos _ (one_mem_openPathSlots b) _ _ (hβ b) hq (hE b))

theorem openPathReferenceTerm_le {n : ℕ} (x y : Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q)
    {E : Fin (n+1) → Finset (Fin 3)} {β : Fin (n+1) → ℝ}
    (hE : ∀ b, 1 ∉ E b) (hβ : ∀ b, 0 ≤ β b) :
    openPathReferenceTerm x q E β ≤
      Real.exp (16 * ∑ i, |x i-y i|) * openPathReferenceTerm y q E β := by
  let d (i : Fin n) := |x i-y i|
  let D := ∑ i, d i
  let S (b : Fin (n+1)) := openPathIncidentLog Fin.succ d b + openPathIncidentLog Fin.castSucc d b
  let T (z : Fin n → ℝ) (b : Fin (n+1)) := maskedReferenceLocalMinor (openPathSlots b)
    (openPathIncidentLog Fin.succ z b) (openPathIncidentLog Fin.castSucc z b) (β b) q (E b)
  have hPos (z : Fin n → ℝ) (b : Fin (n+1)) : 0 < T z b :=
    maskedReferenceLocalMinor_pos _ (one_mem_openPathSlots b) _ _ (hβ b) hq (hE b)
  have hT (b : Fin (n+1)) : T x b ≤ Real.exp (7 * S b) * T y b := by
    have h := maskedReferenceLocalMinor_le _ ⟨1,one_mem_openPathSlots b⟩
      (openPathIncidentLog Fin.succ x b) (openPathIncidentLog Fin.castSucc x b)
      (openPathIncidentLog Fin.succ y b) (openPathIncidentLog Fin.castSucc y b) (hβ b) hq (E b)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (hPos y b).le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add (abs_openPathIncidentLog_sub_le Fin.succ x y b)
        (abs_openPathIncidentLog_sub_le Fin.castSucc x y b)) (by norm_num))
  have hS : (∑ b, 7 * S b) = 14 * D := by
    simp only [S, ← Finset.mul_sum, Finset.sum_add_distrib, sum_openPathIncidentLog]
    unfold D
    ring
  have hp : (∏ b, T x b) ≤ Real.exp (14 * D) * ∏ b, T y b := by
    calc
      _ ≤ ∏ b, Real.exp (7 * S b) * T y b :=
        Finset.prod_le_prod₀ (fun b _ ↦ (hPos x b).le) (fun b _ ↦ hT b)
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, hS]
  change openPathPrefactorMass x * (∏ b, T x b) ≤
    Real.exp (16 * D) * (openPathPrefactorMass y * ∏ b, T y b)
  calc
    _ ≤ (Real.exp (2*D) * openPathPrefactorMass y) * (Real.exp (14*D) * ∏ b, T y b) :=
      mul_le_mul (openPathPrefactorMass_le x y) hp (Finset.prod_nonneg fun b _ ↦ (hPos x b).le)
        (mul_nonneg (Real.exp_pos _).le (openPathPrefactorMass_pos _).le)
    _ = _ := by rw [show 16*D = 2*D+14*D by ring, Real.exp_add]; ring

/-- A positive finite mixture of the terms in (D.2), with reference
probabilities and endpoint branch weights absorbed in the coefficients. -/
noncomputable def openPathReferenceMixture {n : ℕ} {T : Type*} [Fintype T]
    (w : T → ℝ) (E : T → Fin (n+1) → Finset (Fin 3))
    (β : T → Fin (n+1) → ℝ) (q : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ t, w t * openPathReferenceTerm x q (E t) (β t)

theorem openPathReferenceMixture_pos {n : ℕ} {T : Type*} [Fintype T]
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (hw' : ∃ t, 0 < w t)
    (E : T → Fin (n+1) → Finset (Fin 3)) (β : T → Fin (n+1) → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hE : ∀ t b, 1 ∉ E t b) (hβ : ∀ t b, 0 ≤ β t b)
    (x : Fin n → ℝ) : 0 < openPathReferenceMixture w E β q x := by
  obtain ⟨t,ht⟩ := hw'
  unfold openPathReferenceMixture
  exact (mul_pos ht (openPathReferenceTerm_pos x hq (hE t) (hβ t))).trans_le
    (Finset.single_le_sum (fun a _ ↦ mul_nonneg (hw a)
      (openPathReferenceTerm_pos x hq (hE a) (hβ a)).le) (Finset.mem_univ t))

theorem log_openPathReferenceMixture_sub_le {n : ℕ} {T : Type*} [Fintype T]
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (hw' : ∃ t, 0 < w t)
    (E : T → Fin (n+1) → Finset (Fin 3)) (β : T → Fin (n+1) → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hE : ∀ t b, 1 ∉ E t b) (hβ : ∀ t b, 0 ≤ β t b)
    (x y : Fin n → ℝ) :
    Real.log (openPathReferenceMixture w E β q x) -
      Real.log (openPathReferenceMixture w E β q y) ≤ 16 * ∑ i, |x i-y i| := by
  let L := 16 * ∑ i, |x i-y i|
  let G := openPathReferenceMixture w E β q
  have h : G x ≤ Real.exp L * G y := by
    unfold G openPathReferenceMixture
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have ht := mul_le_mul_of_nonneg_left (openPathReferenceTerm_le x y hq (hE t) (hβ t)) (hw t)
    simpa only [L, mul_left_comm] using ht
  have hl := Real.log_le_log (openPathReferenceMixture_pos w hw hw' E β hq hE hβ x) h
  rw [Real.log_mul (Real.exp_ne_zero _) (openPathReferenceMixture_pos w hw hw' E β hq hE hβ y).ne',
    Real.log_exp] at hl
  change Real.log (G x) - Real.log (G y) ≤ L
  linarith only [hl]

theorem log_openPathReferenceMixture_coordinate_sub_le {n : ℕ} {T : Type*} [Fintype T]
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (hw' : ∃ t, 0 < w t)
    (E : T → Fin (n+1) → Finset (Fin 3)) (β : T → Fin (n+1) → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hE : ∀ t b, 1 ∉ E t b) (hβ : ∀ t b, 0 ≤ β t b)
    (i : Fin n) (x : Fin n → ℝ) (a : ℝ) :
    Real.log (openPathReferenceMixture w E β q x) -
      Real.log (openPathReferenceMixture w E β q (openPathCoordinateShift x i a)) ≤ 16 * |a| := by
  have h (j : Fin n) : |x j - openPathCoordinateShift x i a j| = if j=i then |a| else 0 := by
    by_cases hj : j = i
    · subst j
      simp [openPathCoordinateShift_at]
    · rw [openPathCoordinateShift_off x a hj, sub_self, abs_zero, ite_eq_right hj]
  have hl := log_openPathReferenceMixture_sub_le w hw hw' E β hq hE hβ x
    (openPathCoordinateShift x i a)
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hl
  exact hl

end NHBandPoisson
