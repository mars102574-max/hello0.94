import Direct300.Schedule

namespace Direct300.S8094

def slice : Slice := ⟨27909645181, 27912938586, 94233300824, 94244944773, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205838 := by decide +kernel

def plan : Schedule 27909645181 27912938586 94233300824 94244944773 :=
  .leaf slice bounds.1

end Direct300.S8094
