import Direct300.Schedule

namespace Direct300.S1060

def slice : Slice := ⟨4018366663, 4021971085, 12327998303, 12339630274, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225277 := by decide +kernel

def plan : Schedule 4018366663 4021971085 12327998303 12339630274 :=
  .leaf slice bounds.1

end Direct300.S1060
