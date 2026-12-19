import Direct300.Schedule

namespace Direct300.S0502

def slice : Slice := ⟨1975482698, 1979217827, 5837359258, 5848991227, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233446 := by decide +kernel

def plan : Schedule 1975482698 1979217827 5837359258 5848991227 :=
  .leaf slice bounds.1

end Direct300.S0502
