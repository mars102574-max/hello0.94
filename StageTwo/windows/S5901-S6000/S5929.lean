import Direct300.Schedule

namespace Direct300.S5929

def slice : Slice := ⟨20733774449, 20737112512, 69024150360, 69035794312, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208629 := by decide +kernel

def plan : Schedule 20733774449 20737112512 69024150360 69035794312 :=
  .leaf slice bounds.1

end Direct300.S5929
