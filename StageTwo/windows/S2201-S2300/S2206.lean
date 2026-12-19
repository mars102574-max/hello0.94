import Direct300.Schedule

namespace Direct300.S2206

def slice : Slice := ⟨8075334110, 8078822538, 25671431773, 25683076782, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218027 := by decide +kernel

def plan : Schedule 8075334110 8078822538 25671431773 25683076782 :=
  .leaf slice bounds.1

end Direct300.S2206
