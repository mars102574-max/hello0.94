import Direct300.Schedule

namespace Direct300.S5181

def slice : Slice := ⟨18229699522, 18233057301, 60314476207, 60326120154, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209862 := by decide +kernel

def plan : Schedule 18229699522 18233057301 60314476207 60326120154 :=
  .leaf slice bounds.1

end Direct300.S5181
