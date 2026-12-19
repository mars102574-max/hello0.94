import Direct300.Schedule

namespace Direct300.S7880

def slice : Slice := ⟨27204450074, 27207747278, 91741495652, 91753139602, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206076 := by decide +kernel

def plan : Schedule 27204450074 27207747278 91741495652 91753139602 :=
  .leaf slice bounds.1

end Direct300.S7880
