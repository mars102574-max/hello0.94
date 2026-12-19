import Direct300.Schedule

namespace Direct300.S6049

def slice : Slice := ⟨21134168137, 21137503289, 70421424288, 70433068238, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208447 := by decide +kernel

def plan : Schedule 21134168137 21137503289 70421424288 70433068238 :=
  .leaf slice bounds.1

end Direct300.S6049
