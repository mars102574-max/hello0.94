import Direct300.Schedule

namespace Direct300.S4105

def slice : Slice := ⟨14598809901, 14602202567, 47785304679, 47796949688, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212042 := by decide +kernel

def plan : Schedule 14598809901 14602202567 47785304679 47796949688 :=
  .leaf slice bounds.1

end Direct300.S4105
