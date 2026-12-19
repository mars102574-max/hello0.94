import Direct300.Schedule

namespace Direct300.S9354

def slice : Slice := ⟨32046183091, 32049456134, 108904677076, 108916321023, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204566 := by decide +kernel

def plan : Schedule 32046183091 32049456134 108904677076 108916321023 :=
  .leaf slice bounds.1

end Direct300.S9354
