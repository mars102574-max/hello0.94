import Direct300.Schedule

namespace Direct300.S8497

def slice : Slice := ⟨29235495369, 29238781909, 98925812434, 98937456385, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205409 := by decide +kernel

def plan : Schedule 29235495369 29238781909 98925812434 98937456385 :=
  .leaf slice bounds.1

end Direct300.S8497
