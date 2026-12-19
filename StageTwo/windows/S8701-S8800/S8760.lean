import Direct300.Schedule

namespace Direct300.S8760

def slice : Slice := ⟨30099289753, 30102572000, 101988171127, 101999815078, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205141 := by decide +kernel

def plan : Schedule 30099289753 30102572000 101988171127 101999815078 :=
  .leaf slice bounds.1

end Direct300.S8760
