import Direct300.Schedule

namespace Direct300.S8778

def slice : Slice := ⟨30158367734, 30161649692, 102197762218, 102209406168, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205123 := by decide +kernel

def plan : Schedule 30158367734 30161649692 102197762218 102209406168 :=
  .leaf slice bounds.1

end Direct300.S8778
