import Direct300.Schedule

namespace Direct300.S7631

def slice : Slice := ⟨26382879303, 26386181069, 88842152250, 88853796198, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206361 := by decide +kernel

def plan : Schedule 26382879303 26386181069 88842152250 88853796198 :=
  .leaf slice bounds.1

end Direct300.S7631
