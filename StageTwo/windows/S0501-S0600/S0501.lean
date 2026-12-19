import Direct300.Schedule

namespace Direct300.S0501

def slice : Slice := ⟨1971747207, 1975482698, 5825727286, 5837359258, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 233469 := by decide +kernel

def plan : Schedule 1971747207 1975482698 5825727286 5837359258 :=
  .leaf slice bounds.1

end Direct300.S0501
