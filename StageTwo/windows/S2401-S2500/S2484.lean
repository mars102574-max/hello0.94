import Direct300.Schedule

namespace Direct300.S2484

def slice : Slice := ⟨9042469965, 9045939684, 28908744396, 28920389405, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216858 := by decide +kernel

def plan : Schedule 9042469965 9045939684 28908744396 28920389405 :=
  .leaf slice bounds.1

end Direct300.S2484
