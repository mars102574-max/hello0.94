import Direct300.Schedule

namespace Direct300.S2027

def slice : Slice := ⟨7449712563, 7453214452, 23586975085, 23598620098, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218869 := by decide +kernel

def plan : Schedule 7449712563 7453214452 23586975085 23598620098 :=
  .leaf slice bounds.1

end Direct300.S2027
