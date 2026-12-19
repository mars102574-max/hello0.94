import Direct300.Schedule

namespace Direct300.S5020

def slice : Slice := ⟨17688722618, 17692085046, 58439800353, 58451444301, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210152 := by decide +kernel

def plan : Schedule 17688722618 17692085046 58439800353 58451444301 :=
  .leaf slice bounds.1

end Direct300.S5020
