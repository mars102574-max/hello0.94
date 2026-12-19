import Direct300.Schedule

namespace Direct300.S4883

def slice : Slice := ⟨17227789524, 17231156037, 56844579283, 56856223233, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210408 := by decide +kernel

def plan : Schedule 17227789524 17231156037 56844579283 56856223233 :=
  .leaf slice bounds.1

end Direct300.S4883
