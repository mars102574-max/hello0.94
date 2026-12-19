import Direct300.Schedule

namespace Direct300.S7883

def slice : Slice := ⟨27214341631, 27217638781, 91776427500, 91788071451, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206072 := by decide +kernel

def plan : Schedule 27214341631 27217638781 91776427500 91788071451 :=
  .leaf slice bounds.1

end Direct300.S7883
