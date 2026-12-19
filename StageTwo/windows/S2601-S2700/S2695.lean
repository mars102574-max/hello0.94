import Direct300.Schedule

namespace Direct300.S2695

def slice : Slice := ⟨9773223434, 9776680416, 31365841384, 31377486394, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216062 := by decide +kernel

def plan : Schedule 9773223434 9776680416 31365841384 31377486394 :=
  .leaf slice bounds.1

end Direct300.S2695
