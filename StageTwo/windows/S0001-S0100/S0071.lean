import Direct300.Schedule

namespace Direct300.S0071

def slice : Slice := ⟨307229804, 311293156, 816837979, 828292254, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 253960 := by decide +kernel

def plan : Schedule 307229804 311293156 816837979 828292254 :=
  .leaf slice bounds.1

end Direct300.S0071
