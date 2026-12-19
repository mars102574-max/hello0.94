import Direct300.Schedule

namespace Direct300.S9250

def slice : Slice := ⟨31705704578, 31708979187, 107693706337, 107705350288, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204664 := by decide +kernel

def plan : Schedule 31705704578 31708979187 107693706337 107705350288 :=
  .leaf slice bounds.1

end Direct300.S9250
