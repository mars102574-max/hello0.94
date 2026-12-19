import Direct300.Schedule

namespace Direct300.S0072

def slice : Slice := ⟨311293156, 315353517, 828292254, 839746530, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 253773 := by decide +kernel

def plan : Schedule 311293156 315353517 828292254 839746530 :=
  .leaf slice bounds.1

end Direct300.S0072
