import Direct300.Schedule

namespace Direct300.S2270

def slice : Slice := ⟨8298450186, 8301934088, 26416712378, 26428357387, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217744 := by decide +kernel

def plan : Schedule 8298450186 8301934088 26416712378 26428357387 :=
  .leaf slice bounds.1

end Direct300.S2270
