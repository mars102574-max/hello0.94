import Direct300.Schedule

namespace Direct300.S8216

def slice : Slice := ⟨28311312219, 28314603508, 95653862651, 95665506602, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205706 := by decide +kernel

def plan : Schedule 28311312219 28314603508 95653862651 95665506602 :=
  .leaf slice bounds.1

end Direct300.S8216
