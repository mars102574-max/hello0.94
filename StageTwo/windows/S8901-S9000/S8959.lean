import Direct300.Schedule

namespace Direct300.S8959

def slice : Slice := ⟨30752143020, 30755422110, 104305317061, 104316961010, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204944 := by decide +kernel

def plan : Schedule 30752143020 30755422110 104305317061 104316961010 :=
  .leaf slice bounds.1

end Direct300.S8959
