import Direct300.Schedule

namespace Direct300.S7669

def slice : Slice := ⟨26508333343, 26511634403, 89284622326, 89296266276, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206317 := by decide +kernel

def plan : Schedule 26508333343 26511634403 89284622326 89296266276 :=
  .leaf slice bounds.1

end Direct300.S7669
