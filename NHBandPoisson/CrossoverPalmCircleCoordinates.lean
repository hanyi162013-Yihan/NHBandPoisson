module

public import NHBandPoisson.CrossoverAnchoredPalmTail
public import NHBandPoisson.CrossoverContinuumOverlapKernel

/-! Circle coordinates for transporting a normalized Palm density
to its omitted-block mark. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverRankOneMarkTimeIco (a : A) : unitInterval :=
  let x := AddCircle.measurableEquivIco (1:ℝ) 0 a
  ⟨x.val,x.property.1,by simpa only [zero_add] using x.property.2.le⟩

theorem measurable_crossoverRankOneMarkTimeIco : Measurable crossoverRankOneMarkTimeIco := by
  apply Measurable.subtype_mk
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable

theorem crossoverRankOneMarkTimeIco_lt_one (a : A) :
    (crossoverRankOneMarkTimeIco a:ℝ)<1 := by
  change ((AddCircle.measurableEquivIco (1:ℝ) 0 a : Ico (0:ℝ) (0+1)):ℝ)<1
  simpa only [zero_add] using (AddCircle.measurableEquivIco (1:ℝ) 0 a).property.2

theorem crossoverRankOneMarkTimeIco_coe_circle (a : A) :
    ((crossoverRankOneMarkTimeIco a:ℝ):A)=a :=
  (AddCircle.measurableEquivIco (1:ℝ) 0).symm_apply_apply a

theorem crossoverRankOneMarkTimeIco_coe_of_mem_Ico {s : ℝ} (hs : s∈Ico (0:ℝ) 1) :
    (crossoverRankOneMarkTimeIco (s:A):ℝ)=s := by
  have hs' : s∈Ico (0:ℝ) (0+1) := by simpa only [zero_add] using hs
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hs')

theorem crossoverBridgeWrappedTime_add (a : A) (t : unitInterval) :
    crossoverBridgeWrappedTime (crossoverRankOneMarkTimeIco a)
      (crossoverRankOneMarkTimeIco_lt_one a) t =
      crossoverRankOneMarkTimeIco (a+((t:ℝ):A)) := by
  let r := crossoverRankOneMarkTimeIco a
  let w := crossoverBrownianCyclicWrap r t
  have hr := crossoverRankOneMarkTimeIco_lt_one a
  have hw₀ : 0≤w := (crossoverBridgeWrappedTime r hr t).property.1
  have hw₁ : w<1 := by
    unfold w crossoverBrownianCyclicWrap
    have ht := t.property.2
    split <;> linarith
  have hA : (w:A)=a+((t:ℝ):A) := by
    have h := crossoverRankOneMarkTimeIco_coe_circle a
    change ((r:ℝ):A)=a at h
    rw [← h]
    unfold w crossoverBrownianCyclicWrap
    split
    · rw [AddCircle.coe_add]
    · rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero,AddCircle.coe_add]
  apply Subtype.ext
  change w=(crossoverRankOneMarkTimeIco (a+((t:ℝ):A)):ℝ)
  rw [← hA,crossoverRankOneMarkTimeIco_coe_of_mem_Ico ⟨hw₀,hw₁⟩]

theorem crossoverCircularForward_wrap (r t : unitInterval) (ht : (t:ℝ)<1) :
    crossoverCircularForward r (crossoverBrownianCyclicWrap r t)=t := by
  unfold crossoverBrownianCyclicWrap crossoverCircularForward
  have ht₀ := t.property.1
  split <;> split <;> linarith

theorem crossoverCircularForward_marks (p q : A) :
    crossoverCircularForward (crossoverRankOneMarkTimeIco p) (crossoverRankOneMarkTimeIco q) =
      crossoverRankOneMarkTimeIco (q-p) := by
  let r := crossoverRankOneMarkTimeIco p
  let t := crossoverRankOneMarkTimeIco (q-p)
  have h := crossoverBridgeWrappedTime_add p t
  have hT := crossoverRankOneMarkTimeIco_coe_circle (q-p)
  change ((t:ℝ):A) = q-p at hT
  rw [hT,show p+(q-p)=q by abel] at h
  have he := congrArg Subtype.val h
  change crossoverBrownianCyclicWrap r t=(crossoverRankOneMarkTimeIco q:ℝ) at he
  rw [← he]
  exact crossoverCircularForward_wrap r t (crossoverRankOneMarkTimeIco_lt_one (q-p))

theorem crossoverRankOneMarkTime_eq_of_nonzero {a : A} (ha : a≠0) :
    crossoverRankOneMarkTime a = crossoverRankOneMarkTimeIco a := by
  let r := crossoverRankOneMarkTimeIco a
  have hr₀ : 0<(r:ℝ) := by
    rcases lt_or_eq_of_le r.property.1 with h|h
    · exact h
    · exfalso
      apply ha
      have he := crossoverRankOneMarkTimeIco_coe_circle a
      change ((r:ℝ):A)=a at he
      rw [← h,AddCircle.coe_zero] at he
      exact he.symm
  have h := crossoverRankOneMarkTime_coe_of_mem_Ioc (s:=(r:ℝ)) ⟨hr₀,r.property.2⟩
  rw [crossoverRankOneMarkTimeIco_coe_circle a] at h
  exact Subtype.ext h

end NHBandPoisson
