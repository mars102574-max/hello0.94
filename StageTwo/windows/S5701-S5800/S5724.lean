import Direct300.Schedule

namespace Direct300.S5724

def slice : Slice := ⟨20048947347, 20052290532, 66637140732, 66648784680, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208950 := by decide +kernel

def plan : Schedule 20048947347 20052290532 66637140732 66648784680 :=
  .leaf slice bounds.1

end Direct300.S5724
