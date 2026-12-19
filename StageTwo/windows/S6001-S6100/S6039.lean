import Direct300.Schedule

namespace Direct300.S6039

def slice : Slice := ⟨21100815297, 21104150689, 70304984797, 70316628746, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208462 := by decide +kernel

def plan : Schedule 21100815297 21104150689 70304984797 70316628746 :=
  .leaf slice bounds.1

end Direct300.S6039
