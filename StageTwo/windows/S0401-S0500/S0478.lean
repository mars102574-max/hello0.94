import Direct300.Schedule

namespace Direct300.S0478

def slice : Slice := ⟨1885729446, 1889473464, 5558191984, 5569823956, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 234002 := by decide +kernel

def plan : Schedule 1885729446 1889473464 5558191984 5569823956 :=
  .leaf slice bounds.1

end Direct300.S0478
