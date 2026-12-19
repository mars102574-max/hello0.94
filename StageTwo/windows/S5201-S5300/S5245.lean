import Direct300.Schedule

namespace Direct300.S5245

def slice : Slice := ⟨18444540449, 18447896424, 61059688967, 61071332916, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209749 := by decide +kernel

def plan : Schedule 18444540449 18447896424 61059688967 61071332916 :=
  .leaf slice bounds.1

end Direct300.S5245
