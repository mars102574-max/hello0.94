import Direct300.Schedule

namespace Direct300.S8006

def slice : Slice := ⟨27619756726, 27623051680, 93208633276, 93220277225, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205935 := by decide +kernel

def plan : Schedule 27619756726 27623051680 93208633276 93220277225 :=
  .leaf slice bounds.1

end Direct300.S8006
