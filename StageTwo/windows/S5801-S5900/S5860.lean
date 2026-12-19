import Direct300.Schedule

namespace Direct300.S5860

def slice : Slice := ⟨20503388681, 20506728445, 68220717853, 68232361800, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208736 := by decide +kernel

def plan : Schedule 20503388681 20506728445 68220717853 68232361800 :=
  .leaf slice bounds.1

end Direct300.S5860
