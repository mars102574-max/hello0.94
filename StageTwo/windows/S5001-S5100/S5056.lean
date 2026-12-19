import Direct300.Schedule

namespace Direct300.S5056

def slice : Slice := ⟨17809751570, 17813112945, 58858982530, 58870626481, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210086 := by decide +kernel

def plan : Schedule 17809751570 17813112945 58858982530 58870626481 :=
  .leaf slice bounds.1

end Direct300.S5056
