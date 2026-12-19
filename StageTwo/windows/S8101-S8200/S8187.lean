import Direct300.Schedule

namespace Direct300.S8187

def slice : Slice := ⟨28215857356, 28219149145, 95316188118, 95327832069, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205737 := by decide +kernel

def plan : Schedule 28215857356 28219149145 95316188118 95327832069 :=
  .leaf slice bounds.1

end Direct300.S8187
