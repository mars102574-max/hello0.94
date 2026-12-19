import Direct300.Schedule

namespace Direct300.S2634

def slice : Slice := ⟨9562237399, 9565697948, 30655495810, 30667140818, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216285 := by decide +kernel

def plan : Schedule 9562237399 9565697948 30655495810 30667140818 :=
  .leaf slice bounds.1

end Direct300.S2634
