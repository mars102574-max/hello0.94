import Direct300.Schedule

namespace Direct300.S4779

def slice : Slice := ⟨16877505627, 16880875325, 55633608544, 55645252495, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210607 := by decide +kernel

def plan : Schedule 16877505627 16880875325 55633608544 55645252495 :=
  .leaf slice bounds.1

end Direct300.S4779
