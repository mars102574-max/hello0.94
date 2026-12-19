import Direct300.Schedule

namespace Direct300.S6887

def slice : Slice := ⟨23921005110, 23924321537, 80179053891, 80190697840, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207277 := by decide +kernel

def plan : Schedule 23921005110 23924321537 80179053891 80190697840 :=
  .leaf slice bounds.1

end Direct300.S6887
