import Direct300.Schedule

namespace Direct300.S8617

def slice : Slice := ⟨29629762209, 29633046772, 100323086363, 100334730312, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205286 := by decide +kernel

def plan : Schedule 29629762209 29633046772 100323086363 100334730312 :=
  .leaf slice bounds.1

end Direct300.S8617
