import Direct300.Schedule

namespace Direct300.S5286

def slice : Slice := ⟨18582112530, 18585467361, 61537090894, 61548734841, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209677 := by decide +kernel

def plan : Schedule 18582112530 18585467361 61537090894 61548734841 :=
  .leaf slice bounds.1

end Direct300.S5286
