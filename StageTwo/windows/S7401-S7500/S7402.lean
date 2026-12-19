import Direct300.Schedule

namespace Direct300.S7402

def slice : Slice := ⟨25626278287, 25629584394, 86175687836, 86187331783, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206632 := by decide +kernel

def plan : Schedule 25626278287 25629584394 86175687836 86187331783 :=
  .leaf slice bounds.1

end Direct300.S7402
