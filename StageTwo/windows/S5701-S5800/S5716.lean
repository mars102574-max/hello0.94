import Direct300.Schedule

namespace Direct300.S5716

def slice : Slice := ⟨20022200948, 20025544337, 66543989137, 66555633087, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208962 := by decide +kernel

def plan : Schedule 20022200948 20025544337 66543989137 66555633087 :=
  .leaf slice bounds.1

end Direct300.S5716
