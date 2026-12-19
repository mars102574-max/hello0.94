import Direct300.Schedule

namespace Direct300.S6100

def slice : Slice := ⟨21304230395, 21307564330, 71015265708, 71026909661, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208371 := by decide +kernel

def plan : Schedule 21304230395 21307564330 71015265708 71026909661 :=
  .leaf slice bounds.1

end Direct300.S6100
