import Direct300.Schedule

namespace Direct300.S4267

def slice : Slice := ⟨15147951804, 15151338672, 49671796206, 49683441215, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211680 := by decide +kernel

def plan : Schedule 15147951804 15151338672 49671796206 49683441215 :=
  .leaf slice bounds.1

end Direct300.S4267
