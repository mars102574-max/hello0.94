import Direct300.Schedule

namespace Direct300.S5981

def slice : Slice := ⟨20907321283, 20910658077, 69629635728, 69641279679, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208550 := by decide +kernel

def plan : Schedule 20907321283 20910658077 69629635728 69641279679 :=
  .leaf slice bounds.1

end Direct300.S5981
