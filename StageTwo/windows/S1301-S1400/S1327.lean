import Direct300.Schedule

namespace Direct300.S1327

def slice : Slice := ⟨4976077771, 4979648604, 15435468486, 15447113496, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223178 := by decide +kernel

def plan : Schedule 4976077771 4979648604 15435468486 15447113496 :=
  .leaf slice bounds.1

end Direct300.S1327
