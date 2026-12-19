import Direct300.Schedule

namespace Direct300.S7829

def slice : Slice := ⟨27036268749, 27039566875, 91147654231, 91159298182, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206133 := by decide +kernel

def plan : Schedule 27036268749 27039566875 91147654231 91159298182 :=
  .leaf slice bounds.1

end Direct300.S7829
