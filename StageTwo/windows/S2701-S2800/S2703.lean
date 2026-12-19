import Direct300.Schedule

namespace Direct300.S2703

def slice : Slice := ⟨9800877673, 9804334193, 31459001461, 31470646468, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216033 := by decide +kernel

def plan : Schedule 9800877673 9804334193 31459001461 31470646468 :=
  .leaf slice bounds.1

end Direct300.S2703
