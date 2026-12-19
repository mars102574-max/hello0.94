import Direct300.Schedule

namespace Direct300.S8620

def slice : Slice := ⟨29639615850, 29642900364, 100358018214, 100369662163, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205283 := by decide +kernel

def plan : Schedule 29639615850 29642900364 100358018214 100369662163 :=
  .leaf slice bounds.1

end Direct300.S8620
