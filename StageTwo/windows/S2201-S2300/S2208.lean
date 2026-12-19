import Direct300.Schedule

namespace Direct300.S2208

def slice : Slice := ⟨8082310895, 8085799179, 25694721794, 25706366802, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218018 := by decide +kernel

def plan : Schedule 8082310895 8085799179 25694721794 25706366802 :=
  .leaf slice bounds.1

end Direct300.S2208
