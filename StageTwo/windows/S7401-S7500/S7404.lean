import Direct300.Schedule

namespace Direct300.S7404

def slice : Slice := ⟨25632890483, 25636196552, 86198975736, 86210619686, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206630 := by decide +kernel

def plan : Schedule 25632890483 25636196552 86198975736 86210619686 :=
  .leaf slice bounds.1

end Direct300.S7404
