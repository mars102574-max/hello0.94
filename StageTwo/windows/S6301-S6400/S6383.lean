import Direct300.Schedule

namespace Direct300.S6383

def slice : Slice := ⟨22246800625, 22250127995, 74310503391, 74322147340, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207961 := by decide +kernel

def plan : Schedule 22246800625 22250127995 74310503391 74322147340 :=
  .leaf slice bounds.1

end Direct300.S6383
