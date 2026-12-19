import Direct300.Schedule

namespace Direct300.S5063

def slice : Slice := ⟨17833280581, 17836641752, 58940490174, 58952134124, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210074 := by decide +kernel

def plan : Schedule 17833280581 17836641752 58940490174 58952134124 :=
  .leaf slice bounds.1

end Direct300.S5063
