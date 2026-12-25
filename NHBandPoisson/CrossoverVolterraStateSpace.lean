module

public import NHBandPoisson.GinibreResetVolterra
public import NHBandPoisson.CrossoverDeterminantStateSpace
public import Mathlib.LinearAlgebra.Matrix.Block

/-! The Volterra transfer across interval starts satisfies a one-step
linear recurrence. Its transition is strictly lower block triangular. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
local notation "J" => Fin L
local notation "I" => J×F
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix I I ℂ

def ginibreVolterraSiteTransfer (H : J → M) (a b : J) : M :=
  (H a)ᴴ*(H b)⁻¹ᴴ

theorem ginibreVolterraSiteTransfer_mul (H : J → M)
    (hH : ∀ i, IsUnit (H i).det) (a b c : J) :
    ginibreVolterraSiteTransfer H a b*ginibreVolterraSiteTransfer H b c =
      ginibreVolterraSiteTransfer H a c := by
  have h : (H b)⁻¹ᴴ*(H b)ᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,(H b).mul_nonsing_inv (hH b),Matrix.conjTranspose_one]
  simp only [ginibreVolterraSiteTransfer,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((H b)⁻¹ᴴ),h,Matrix.one_mul]

def ginibrePreviousSite (q : J) : J :=
  ⟨q.val-1,(Nat.sub_le _ _).trans_lt q.isLt⟩

theorem ginibrePreviousSite_le_of_lt {a b : J} (h : a<b) :
    a≤ginibrePreviousSite b := by
  change a.val<b.val at h
  change a.val≤b.val-1
  omega

theorem ginibrePreviousSite_lt {q : J} (hq : 0<q.val) :
    ginibrePreviousSite q<q := by
  change q.val-1<q.val
  omega

def ginibreVolterraActiveStart (s : J → J) (q : J) : Prop :=
  s q=q ∧ 0<q.val

instance (s : J → J) (q : J) : Decidable (ginibreVolterraActiveStart s q) :=
  inferInstanceAs (Decidable (s q=q ∧ 0<q.val))

def ginibreVolterraStateOutput (H : J → M) (s : J → J) : P :=
  fun a q ↦ if s a.1=q.1 then ginibreVolterraSiteTransfer H a.1 q.1 a.2 q.2 else 0

def ginibreVolterraStatePrefix (H : J → M) (s : J → J) : P :=
  fun q b ↦ if s q.1=q.1 ∧ b.1<q.1 then ginibreVolterraSiteTransfer H q.1 b.1 q.2 b.2 else 0

def ginibreVolterraStateStep (H : J → M) (s : J → J) : P :=
  fun q p ↦ if ginibreVolterraActiveStart s q.1 ∧ s (ginibrePreviousSite q.1)=p.1 then
    ginibreVolterraSiteTransfer H q.1 p.1 q.2 p.2 else 0

def ginibreVolterraStateInput (H : J → M) (s : J → J) : P :=
  fun q b ↦ if ginibreVolterraActiveStart s q.1 ∧ s (ginibrePreviousSite q.1)≤b.1 ∧ b.1<q.1 then
    ginibreVolterraSiteTransfer H q.1 b.1 q.2 b.2 else 0

theorem ginibreVolterraCut_sub_reset_eq_state
    (H : J → M) (hH : ∀ i, IsUnit (H i).det) (s : J → J)
    (hStart : ∀ i : J, s i ≤ i) (hIdem : ∀ i, s (s i)=s i) :
    ginibreCutVolterraMatrix H-ginibreResetVolterraMatrix H s Fin.val =
      ginibreVolterraStateOutput H s*ginibreVolterraStatePrefix H s := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single (s a)]
  · by_cases h : b<s a
    · have hab := h.trans_le (hStart a)
      have hn : ¬ (s a).val≤b.val := not_le_of_gt h
      simp only [Matrix.sub_apply,ginibreCutVolterraMatrix,ginibreResetVolterraMatrix,
        ginibreVolterraStateOutput,ginibreVolterraStatePrefix,hab,hIdem,h,and_self,ite_true,
        hn,false_and,ite_false,sub_zero]
      change ginibreVolterraSiteTransfer H a b i j =
        (ginibreVolterraSiteTransfer H a (s a)*ginibreVolterraSiteTransfer H (s a) b) i j
      rw [ginibreVolterraSiteTransfer_mul H hH]
    · have h' : (s a).val≤b.val := le_of_not_gt h
      simp only [ginibreVolterraStatePrefix,h,and_false,ite_false,mul_zero,Finset.sum_const_zero]
      by_cases hab : b<a <;> simp [Matrix.sub_apply,ginibreCutVolterraMatrix,ginibreResetVolterraMatrix,hab,h']
  · intro q _ hq
    simp [ginibreVolterraStateOutput,Ne.symm hq]
  · simp

theorem ginibreVolterraStateStep_mul_prefix (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (s : J → J) (hStart : ∀ i : J, s i ≤ i) (hIdem : ∀ i, s (s i)=s i) :
    (1-ginibreVolterraStateStep H s)*ginibreVolterraStatePrefix H s =
      ginibreVolterraStateInput H s := by
  rw [Matrix.sub_mul,Matrix.one_mul]
  ext ⟨q,i⟩ ⟨b,j⟩
  rw [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single (s (ginibrePreviousSite q))]
  · by_cases hq : ginibreVolterraActiveStart s q
    · let p := s (ginibrePreviousSite q)
      have hq₁ : s q=q := hq.1
      have hp : s p=p := hIdem _
      have hpq : p<q := (hStart _).trans_lt (ginibrePreviousSite_lt hq.2)
      by_cases hb : b<p
      · have hbq := hb.trans hpq
        have hn := not_le_of_gt hb
        dsimp only [p] at hp hb hn
        simp only [ginibreVolterraStatePrefix,ginibreVolterraStateStep,ginibreVolterraStateInput,
          hq₁,hp,hq,hb,hbq,hn,and_self,ite_true,false_and,and_false,ite_false]
        change ginibreVolterraSiteTransfer H q b i j -
          (ginibreVolterraSiteTransfer H q p*ginibreVolterraSiteTransfer H p b) i j=0
        rw [ginibreVolterraSiteTransfer_mul H hH,sub_self]
      · have hpb : p≤b := le_of_not_gt hb
        simp only [ginibreVolterraStatePrefix,ginibreVolterraStateStep,ginibreVolterraStateInput,
          hq₁,hq,show s (ginibrePreviousSite q)≤b from hpb,
          show ¬b<s (ginibrePreviousSite q) from hb,true_and,and_false,ite_false,mul_zero,
          Finset.sum_const_zero,sub_zero]
    · have hs : ¬ (s q=q ∧ b<q) := fun h ↦ hq ⟨h.1,Nat.zero_lt_of_lt h.2⟩
      simp [ginibreVolterraStateStep,ginibreVolterraStatePrefix,ginibreVolterraStateInput,hq,hs]
  · intro p _ hp
    simp [ginibreVolterraStateStep,Ne.symm hp]
  · simp

theorem ginibreVolterraStateStep_zero (H : J → M) (s : J → J)
    (hStart : ∀ i : J, s i ≤ i) {q p : I} (hq : q.1≤p.1) :
    ginibreVolterraStateStep H s q p=0 := by
  apply ite_eq_right
  rintro ⟨h,e⟩
  have := (hStart (ginibrePreviousSite q.1)).trans_lt (ginibrePreviousSite_lt h.2)
  exact (not_lt_of_ge hq) (e ▸ this)

theorem trace_ginibreVolterraStateStep (H : J → M) (s : J → J)
    (hStart : ∀ i : J, s i ≤ i) : (ginibreVolterraStateStep H s).trace=0 := by
  simp only [Matrix.trace,Matrix.diag_apply,ginibreVolterraStateStep_zero H s hStart le_rfl,
    Finset.sum_const_zero]

theorem det_one_sub_ginibreVolterraStateStep (H : J → M) (s : J → J)
    (hStart : ∀ i : J, s i ≤ i) : ((1:P)-ginibreVolterraStateStep H s).det=1 := by
  let r : I → (J)ᵒᵈ := fun i ↦ OrderDual.toDual i.1
  let A := (1:P)-ginibreVolterraStateStep H s
  have hA : A.BlockTriangular r := by
    intro q p h
    have hpq : q.1<p.1 := h
    have hne : q≠p := fun e ↦ (ne_of_lt hpq) (congrArg Prod.fst e)
    simp [A,Matrix.sub_apply,Matrix.one_apply_ne hne,ginibreVolterraStateStep_zero H s hStart hpq.le]
  rw [hA.det_fintype]
  have h (p : Jᵒᵈ) : A.toSquareBlock r p=1 := by
    ext q t
    have hqt : q.val.1=t.val.1 :=
      OrderDual.toDual.injective (q.property.trans t.property.symm)
    change A q.val t.val=(1:Matrix {a // r a=p} {a // r a=p} ℂ) q t
    rw [show A q.val t.val=(1:P) q.val t.val by
      simp [A,Matrix.sub_apply,ginibreVolterraStateStep_zero H s hStart hqt.le]]
    simp [Matrix.one_apply,Subtype.ext_iff]
  simp only [h,Matrix.det_one,Finset.prod_const_one]

end NHBandPoisson
