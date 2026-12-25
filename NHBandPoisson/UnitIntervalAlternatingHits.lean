module

public import NHBandPoisson.UnitIntervalHitReflection
public import Mathlib.Topology.Maps.Proper.Basic

/-! Alternating closed hits are witnessed by ordered times in a compact
parameter space. The two possible starting directions obey a union and
intersection identity at successive crossing lengths. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def signedLevelOffset (c : ℝ) (up : Bool) (x : ℝ) : ℝ :=
  if up then x-c else c-x

theorem continuous_signedLevelOffset (c : ℝ) (up : Bool) : Continuous (signedLevelOffset c up) := by
  cases up
  · exact continuous_const.sub continuous_id
  · exact continuous_id.sub continuous_const

def unitIntervalAlternatingHitsFrom (a c : ℝ) (f : C(unitInterval, ℝ)) :
    ℕ → Bool → unitInterval → Prop
  | 0, _, _ => True
  | n+1, up, s => ∃ t ≥ s, a ≤ signedLevelOffset c up (f t) ∧
      unitIntervalAlternatingHitsFrom a c f n (!up) t

def unitIntervalAlternatingHitSet (a c : ℝ) (n : ℕ) (up : Bool) : Set C(unitInterval, ℝ) :=
  {f | unitIntervalAlternatingHitsFrom a c f n up 0}

theorem unitIntervalAlternatingHitsFrom_mono_time {a c : ℝ} {f : C(unitInterval, ℝ)}
    {n : ℕ} {up : Bool} {s t : unitInterval} (h : s ≤ t)
    (hHit : unitIntervalAlternatingHitsFrom a c f n up t) :
    unitIntervalAlternatingHitsFrom a c f n up s := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨u,hu,hLevel,hTail⟩ := hHit
    exact ⟨u,h.trans hu,hLevel,hTail⟩

theorem unitIntervalAlternatingHitsFrom_of_succ {a c : ℝ} {f : C(unitInterval, ℝ)}
    {n : ℕ} {up : Bool} {s : unitInterval}
    (h : unitIntervalAlternatingHitsFrom a c f (n+1) up s) :
    unitIntervalAlternatingHitsFrom a c f n up s := by
  induction n generalizing up s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨t,ht,hLevel,hTail⟩ := h
    exact ⟨t,ht,hLevel,ih hTail⟩

theorem unitIntervalAlternatingHitsFrom_iff_fin (a c : ℝ) (f : C(unitInterval, ℝ))
    (n : ℕ) (up : Bool) (s : unitInterval) :
    unitIntervalAlternatingHitsFrom a c f n up s ↔
      ∃ t : Fin n → unitInterval, Monotone t ∧ (∀ i, s ≤ t i) ∧
        ∀ i, a ≤ signedLevelOffset c ((Bool.not^[i.val]) up) (f (t i)) := by
  induction n generalizing up s with
  | zero =>
    simp only [unitIntervalAlternatingHitsFrom,Fin.forall_fin_zero,true_and,true_iff]
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,trivial⟩
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨t,ht,hLevel,hTail⟩ := h
      obtain ⟨ts,hMono,hAfter,hAlt⟩ := (ih (!up) t).mp hTail
      refine ⟨Fin.cons t ts,?_,?_,?_⟩
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · simp
        · simpa using hAfter _
        · exact (Nat.not_succ_le_zero _ hij).elim
        · simpa using hMono (show _ ≤ _ from Nat.le_of_succ_le_succ hij)
      · exact Fin.cases (by simpa using ht) (fun i ↦ by simpa using ht.trans (hAfter i))
      · refine Fin.cases (by simpa using hLevel) (fun i ↦ ?_)
        simpa only [Fin.cons_succ,Fin.val_succ,Function.iterate_succ_apply] using hAlt i
    · rintro ⟨t,hMono,hAfter,hAlt⟩
      refine ⟨t 0,hAfter 0,by simpa using hAlt 0,(ih (!up) (t 0)).mpr ?_⟩
      refine ⟨t ∘ Fin.succ,hMono.comp Fin.strictMono_succ.monotone,fun i ↦ hMono (Fin.zero_le _),fun i ↦ ?_⟩
      simpa only [Function.comp_apply,Fin.val_succ,Function.iterate_succ_apply] using hAlt i.succ

theorem isClosed_unitIntervalAlternatingHitSet (a c : ℝ) (n : ℕ) (up : Bool) :
    IsClosed (unitIntervalAlternatingHitSet a c n up) := by
  let X := C(unitInterval, ℝ)
  let Y := Fin n → unitInterval
  let K : Set (X × Y) := {p | Monotone p.2 ∧ ∀ i, a ≤
    signedLevelOffset c ((Bool.not^[i.val]) up) (p.1 (p.2 i))}
  have hK : IsClosed K := by
    have hMono : IsClosed {p : X × Y | Monotone p.2} := by
      rw [show {p : X × Y | Monotone p.2} = ⋂ i : Fin n, ⋂ j : Fin n,
        {p | i ≤ j → p.2 i ≤ p.2 j} by ext p; simp [Monotone]]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      by_cases h : i ≤ j
      · simp only [h,true_implies]
        exact isClosed_le ((continuous_apply i).comp continuous_snd) ((continuous_apply j).comp continuous_snd)
      · simp [h]
    apply hMono.inter
    change IsClosed {p : X × Y | ∀ i, a ≤ signedLevelOffset c ((Bool.not^[i.val]) up) (p.1 (p.2 i))}
    rw [show {p : X × Y | ∀ i, a ≤ signedLevelOffset c ((Bool.not^[i.val]) up)
      (p.1 (p.2 i))} = ⋂ i : Fin n, {p | a ≤ signedLevelOffset c ((Bool.not^[i.val]) up)
      (p.1 (p.2 i))} by ext p; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((continuous_signedLevelOffset _ _).comp (continuous_fst.eval ((continuous_apply i).comp continuous_snd)))
  rw [show unitIntervalAlternatingHitSet a c n up = Prod.fst '' K by
    ext f
    rw [show f ∈ unitIntervalAlternatingHitSet a c n up ↔
      unitIntervalAlternatingHitsFrom a c f n up 0 from Iff.rfl,
      unitIntervalAlternatingHitsFrom_iff_fin]
    constructor
    · rintro ⟨t,ht,_,hAlt⟩
      exact ⟨(f,t),⟨ht,hAlt⟩,rfl⟩
    · rintro ⟨⟨g,t⟩,⟨ht,hAlt⟩,rfl⟩
      exact ⟨t,ht,fun i ↦ (t i).2.1,hAlt⟩]
  exact isClosedMap_fst_of_compactSpace K hK

theorem unitIntervalAlternatingHitsFrom_of_uniform_error
    {a b c ε : ℝ} {f g : C(unitInterval, ℝ)} (hLevel : b+ε ≤ a)
    (hError : ∀ t, |f t-g t| ≤ ε) {n : ℕ} {up : Bool} {s : unitInterval}
    (h : unitIntervalAlternatingHitsFrom a c f n up s) :
    unitIntervalAlternatingHitsFrom b c g n up s := by
  induction n generalizing up s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨t,ht,hAt,hTail⟩ := h
    refine ⟨t,ht,?_,ih hTail⟩
    obtain ⟨hl,hu⟩ := abs_le.mp (hError t)
    cases up <;> simp [signedLevelOffset] at hAt ⊢ <;> linarith

theorem unitIntervalAlternatingHitsFrom_neg_center (a c : ℝ) (f : C(unitInterval, ℝ))
    (n : ℕ) (up : Bool) (s : unitInterval) :
    unitIntervalAlternatingHitsFrom a c (-f) n up s ↔
      unitIntervalAlternatingHitsFrom a (-c) f n (!up) s := by
  induction n generalizing up s with
  | zero => rfl
  | succ n ih =>
    simp only [unitIntervalAlternatingHitsFrom,ContinuousMap.neg_apply]
    apply exists_congr
    intro t
    apply and_congr_right
    intro _
    have he : signedLevelOffset c up (-f t) = signedLevelOffset (-c) (!up) (f t) := by
      cases up <;> simp [signedLevelOffset] <;> ring
    rw [he]
    exact and_congr_right fun _ ↦ ih (!up) t

theorem unitIntervalAlternatingHitsFrom_neg (a : ℝ) (f : C(unitInterval, ℝ))
    (n : ℕ) (up : Bool) (s : unitInterval) :
    unitIntervalAlternatingHitsFrom a 0 (-f) n up s ↔
      unitIntervalAlternatingHitsFrom a 0 f n (!up) s := by
  simpa only [neg_zero] using unitIntervalAlternatingHitsFrom_neg_center a 0 f n up s

theorem unitIntervalAlternatingHitSet_inter_eq_union_succ (a c : ℝ) (n : ℕ) :
    unitIntervalAlternatingHitSet a c (n+1) true ∩ unitIntervalAlternatingHitSet a c (n+1) false =
      unitIntervalAlternatingHitSet a c (n+2) true ∪ unitIntervalAlternatingHitSet a c (n+2) false := by
  ext f
  change (unitIntervalAlternatingHitsFrom a c f (n+1) true 0 ∧
    unitIntervalAlternatingHitsFrom a c f (n+1) false 0) ↔
    (unitIntervalAlternatingHitsFrom a c f (n+2) true 0 ∨
      unitIntervalAlternatingHitsFrom a c f (n+2) false 0)
  constructor
  · rintro ⟨⟨u,hu,hU,hTailU⟩,⟨v,hv,hV,hTailV⟩⟩
    rcases le_total u v with huv | hvu
    · exact Or.inl ⟨u,hu,hU,v,huv,hV,hTailV⟩
    · exact Or.inr ⟨v,hv,hV,u,hvu,hU,hTailU⟩
  · rintro (h | h)
    · have hShort := unitIntervalAlternatingHitsFrom_of_succ h
      obtain ⟨u,hu,_,hTail⟩ := h
      exact ⟨hShort,unitIntervalAlternatingHitsFrom_mono_time hu hTail⟩
    · have hShort := unitIntervalAlternatingHitsFrom_of_succ h
      obtain ⟨v,hv,_,hTail⟩ := h
      exact ⟨unitIntervalAlternatingHitsFrom_mono_time hv hTail,hShort⟩

end NHBandPoisson
