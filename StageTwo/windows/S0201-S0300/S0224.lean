import Direct300.Schedule

namespace Direct300.S0224

def slice : Slice := ⟨917332952, 921229699, 2598634898, 2610295165, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 243547 := by decide +kernel

def plan : Schedule 917332952 921229699 2598634898 2610295165 :=
  .leaf slice bounds.1

end Direct300.S0224
