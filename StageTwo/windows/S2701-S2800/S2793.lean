import Direct300.Schedule

namespace Direct300.S2793

def slice : Slice := ⟨10111736633, 10115188063, 32507052308, 32518697317, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215715 := by decide +kernel

def plan : Schedule 10111736633 10115188063 32507052308 32518697317 :=
  .leaf slice bounds.1

end Direct300.S2793
