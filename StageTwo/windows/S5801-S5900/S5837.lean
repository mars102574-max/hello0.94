import Direct300.Schedule

namespace Direct300.S5837

def slice : Slice := ⟨20426567224, 20429907561, 67952907015, 67964550964, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208772 := by decide +kernel

def plan : Schedule 20426567224 20429907561 67952907015 67964550964 :=
  .leaf slice bounds.1

end Direct300.S5837
