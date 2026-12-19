import Direct300.Schedule

namespace Direct300.S2882

def slice : Slice := ⟨10418698796, 10422145365, 33543458148, 33555103157, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215411 := by decide +kernel

def plan : Schedule 10418698796 10422145365 33543458148 33555103157 :=
  .leaf slice bounds.1

end Direct300.S2882
