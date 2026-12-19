import Direct300.Schedule

namespace Direct300.S7034

def slice : Slice := ⟨24408297928, 24411611326, 81890714456, 81902358404, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207088 := by decide +kernel

def plan : Schedule 24408297928 24411611326 81890714456 81902358404 :=
  .leaf slice bounds.1

end Direct300.S7034
