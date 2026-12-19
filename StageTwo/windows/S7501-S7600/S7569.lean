import Direct300.Schedule

namespace Direct300.S7569

def slice : Slice := ⟨26178133255, 26181436183, 88120227386, 88131871336, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206433 := by decide +kernel

def plan : Schedule 26178133255 26181436183 88120227386 88131871336 :=
  .leaf slice bounds.1

end Direct300.S7569
