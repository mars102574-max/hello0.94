import Direct300.Schedule

namespace Direct300.S8498

def slice : Slice := ⟨29238781909, 29242068432, 98937456385, 98949100335, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205408 := by decide +kernel

def plan : Schedule 29238781909 29242068432 98937456385 98949100335 :=
  .leaf slice bounds.1

end Direct300.S8498
