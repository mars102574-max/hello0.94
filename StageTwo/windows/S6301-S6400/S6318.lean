import Direct300.Schedule

namespace Direct300.S6318

def slice : Slice := ⟨22030472831, 22033801681, 73553646679, 73565290630, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208054 := by decide +kernel

def plan : Schedule 22030472831 22033801681 73553646679 73565290630 :=
  .leaf slice bounds.1

end Direct300.S6318
