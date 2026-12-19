import Direct300.Schedule

namespace Direct300.S5566

def slice : Slice := ⟨19520400864, 19523748136, 64797396726, 64809040677, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209205 := by decide +kernel

def plan : Schedule 19520400864 19523748136 64797396726 64809040677 :=
  .leaf slice bounds.1

end Direct300.S5566
