import Direct300.Schedule

namespace Direct300.S9091

def slice : Slice := ⟨31184848111, 31188125149, 105842318382, 105853962333, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204815 := by decide +kernel

def plan : Schedule 31184848111 31188125149 105842318382 105853962333 :=
  .leaf slice bounds.1

end Direct300.S9091
