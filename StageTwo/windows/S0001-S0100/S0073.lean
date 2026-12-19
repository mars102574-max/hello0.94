import Direct300.Schedule

namespace Direct300.S0073

def slice : Slice := ⟨315353517, 319410932, 839746530, 851200807, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 253589 := by decide +kernel

def plan : Schedule 315353517 319410932 839746530 851200807 :=
  .leaf slice bounds.1

end Direct300.S0073
