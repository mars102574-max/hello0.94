import Direct300.Schedule

namespace Direct300.S5370

def slice : Slice := ⟨18863822133, 18867174652, 62515182642, 62526826591, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209533 := by decide +kernel

def plan : Schedule 18863822133 18867174652 62515182642 62526826591 :=
  .leaf slice bounds.1

end Direct300.S5370
