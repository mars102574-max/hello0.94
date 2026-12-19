import Direct300.Schedule

namespace Direct300.S2552

def slice : Slice := ⟨9278268484, 9281733974, 29700605036, 29712250047, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216594 := by decide +kernel

def plan : Schedule 9278268484 9281733974 29700605036 29712250047 :=
  .leaf slice bounds.1

end Direct300.S2552
