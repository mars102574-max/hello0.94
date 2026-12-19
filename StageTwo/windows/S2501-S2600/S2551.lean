import Direct300.Schedule

namespace Direct300.S2551

def slice : Slice := ⟨9274802933, 9278268484, 29688960028, 29700605036, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216597 := by decide +kernel

def plan : Schedule 9274802933 9278268484 29688960028 29700605036 :=
  .leaf slice bounds.1

end Direct300.S2551
