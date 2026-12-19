import Direct300.Schedule

namespace Direct300.S9286

def slice : Slice := ⟨31823580953, 31826855017, 108112888516, 108124532464, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204629 := by decide +kernel

def plan : Schedule 31823580953 31826855017 108112888516 108124532464 :=
  .leaf slice bounds.1

end Direct300.S9286
