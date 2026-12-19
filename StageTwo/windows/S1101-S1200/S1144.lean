import Direct300.Schedule

namespace Direct300.S1144

def slice : Slice := ⟨4320597773, 4324189355, 13305083752, 13316715721, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224474 := by decide +kernel

def plan : Schedule 4320597773 4324189355 13305083752 13316715721 :=
  .leaf slice bounds.1

end Direct300.S1144
