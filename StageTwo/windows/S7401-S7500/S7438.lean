import Direct300.Schedule

namespace Direct300.S7438

def slice : Slice := ⟨25745286039, 25748591455, 86594870013, 86606513965, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206589 := by decide +kernel

def plan : Schedule 25745286039 25748591455 86594870013 86606513965 :=
  .leaf slice bounds.1

end Direct300.S7438
