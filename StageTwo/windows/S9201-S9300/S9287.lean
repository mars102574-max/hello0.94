import Direct300.Schedule

namespace Direct300.S9287

def slice : Slice := ⟨31826855017, 31830129067, 108124532464, 108136176416, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204629 := by decide +kernel

def plan : Schedule 31826855017 31830129067 108124532464 108136176416 :=
  .leaf slice bounds.1

end Direct300.S9287
