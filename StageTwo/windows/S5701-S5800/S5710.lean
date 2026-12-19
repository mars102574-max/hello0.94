import Direct300.Schedule

namespace Direct300.S5710

def slice : Slice := ⟨20002140077, 20005483619, 66474125442, 66485769390, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208972 := by decide +kernel

def plan : Schedule 20002140077 20005483619 66474125442 66485769390 :=
  .leaf slice bounds.1

end Direct300.S5710
