import Direct300.Schedule

namespace Direct300.S6855

def slice : Slice := ⟨23814868425, 23818185520, 79806447512, 79818091460, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207319 := by decide +kernel

def plan : Schedule 23814868425 23818185520 79806447512 79818091460 :=
  .leaf slice bounds.1

end Direct300.S6855
