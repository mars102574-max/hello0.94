import Direct300.Schedule

namespace Direct300.S2712

def slice : Slice := ⟨9831984286, 9835440289, 31563806545, 31575451554, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216001 := by decide +kernel

def plan : Schedule 9831984286 9835440289 31563806545 31575451554 :=
  .leaf slice bounds.1

end Direct300.S2712
