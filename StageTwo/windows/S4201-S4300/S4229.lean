import Direct300.Schedule

namespace Direct300.S4229

def slice : Slice := ⟨15019224758, 15022612964, 49229285849, 49240930857, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211763 := by decide +kernel

def plan : Schedule 15019224758 15022612964 49229285849 49240930857 :=
  .leaf slice bounds.1

end Direct300.S4229
