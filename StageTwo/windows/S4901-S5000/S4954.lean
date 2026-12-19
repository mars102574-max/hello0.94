import Direct300.Schedule

namespace Direct300.S4954

def slice : Slice := ⟨17466737110, 17470101491, 57671299690, 57682943641, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210274 := by decide +kernel

def plan : Schedule 17466737110 17470101491 57671299690 57682943641 :=
  .leaf slice bounds.1

end Direct300.S4954
