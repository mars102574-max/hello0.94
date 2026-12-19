import Direct300.Schedule

namespace Direct300.S9326

def slice : Slice := ⟨31954531793, 31957805256, 108578646491, 108590290440, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204592 := by decide +kernel

def plan : Schedule 31954531793 31957805256 108578646491 108590290440 :=
  .leaf slice bounds.1

end Direct300.S9326
