import Direct300.Schedule

namespace Direct300.S7403

def slice : Slice := ⟨25629584394, 25632890483, 86187331783, 86198975736, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206631 := by decide +kernel

def plan : Schedule 25629584394 25632890483 86187331783 86198975736 :=
  .leaf slice bounds.1

end Direct300.S7403
