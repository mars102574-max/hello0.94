import Direct300.Schedule

namespace Direct300.S2207

def slice : Slice := ⟨8078822538, 8082310895, 25683076782, 25694721794, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218023 := by decide +kernel

def plan : Schedule 8078822538 8082310895 25683076782 25694721794 :=
  .leaf slice bounds.1

end Direct300.S2207
