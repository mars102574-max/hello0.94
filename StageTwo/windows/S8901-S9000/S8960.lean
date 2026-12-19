import Direct300.Schedule

namespace Direct300.S8960

def slice : Slice := ⟨30755422110, 30758701184, 104316961010, 104328604959, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204943 := by decide +kernel

def plan : Schedule 30755422110 30758701184 104316961010 104328604959 :=
  .leaf slice bounds.1

end Direct300.S8960
