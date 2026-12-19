import Direct300.Schedule

namespace Direct300.S2718

def slice : Slice := ⟨9852719445, 9856175104, 31633676602, 31645321610, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215979 := by decide +kernel

def plan : Schedule 9852719445 9856175104 31633676602 31645321610 :=
  .leaf slice bounds.1

end Direct300.S2718
