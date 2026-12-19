import Direct300.Schedule

namespace Direct300.S8318

def slice : Slice := ⟨28646935379, 28650224923, 96841545492, 96853189439, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205597 := by decide +kernel

def plan : Schedule 28646935379 28650224923 96841545492 96853189439 :=
  .leaf slice bounds.1

end Direct300.S8318
