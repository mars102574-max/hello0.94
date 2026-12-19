import Direct300.Schedule

namespace Direct300.S6841

def slice : Slice := ⟨23768426886, 23771744275, 79643432220, 79655076169, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207337 := by decide +kernel

def plan : Schedule 23768426886 23771744275 79643432220 79655076169 :=
  .leaf slice bounds.1

end Direct300.S6841
