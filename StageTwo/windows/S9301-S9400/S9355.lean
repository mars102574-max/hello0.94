import Direct300.Schedule

namespace Direct300.S9355

def slice : Slice := ⟨32049456134, 32052729163, 108916321023, 108927964975, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204565 := by decide +kernel

def plan : Schedule 32049456134 32052729163 108916321023 108927964975 :=
  .leaf slice bounds.1

end Direct300.S9355
