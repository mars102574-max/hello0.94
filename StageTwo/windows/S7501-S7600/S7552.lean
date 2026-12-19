import Direct300.Schedule

namespace Direct300.S7552

def slice : Slice := ⟨26121980603, 26125283851, 87922280245, 87933924196, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206453 := by decide +kernel

def plan : Schedule 26121980603 26125283851 87922280245 87933924196 :=
  .leaf slice bounds.1

end Direct300.S7552
