import Direct300.Schedule

namespace Direct300.S7919

def slice : Slice := ⟨27333027696, 27336324200, 92195609677, 92207253630, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206032 := by decide +kernel

def plan : Schedule 27333027696 27336324200 92195609677 92207253630 :=
  .leaf slice bounds.1

end Direct300.S7919
