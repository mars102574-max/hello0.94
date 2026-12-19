import Direct300.Schedule

namespace Direct300.S4508

def slice : Slice := ⟨15963151386, 15966529750, 52478098254, 52489742205, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211148 := by decide +kernel

def plan : Schedule 15963151386 15966529750 52478098254 52489742205 :=
  .leaf slice bounds.1

end Direct300.S4508
