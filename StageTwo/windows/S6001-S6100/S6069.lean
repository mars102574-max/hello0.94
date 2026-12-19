import Direct300.Schedule

namespace Direct300.S6069

def slice : Slice := ⟨21200866625, 21204201299, 70654303276, 70665947229, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208418 := by decide +kernel

def plan : Schedule 21200866625 21204201299 70654303276 70665947229 :=
  .leaf slice bounds.1

end Direct300.S6069
