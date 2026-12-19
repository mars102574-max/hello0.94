import Direct300.Schedule

namespace Direct300.S5088

def slice : Slice := ⟨17917301138, 17920661583, 59231588911, 59243232860, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210028 := by decide +kernel

def plan : Schedule 17917301138 17920661583 59231588911 59243232860 :=
  .leaf slice bounds.1

end Direct300.S5088
