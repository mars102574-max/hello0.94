import Direct300.Schedule

namespace Direct300.S2563

def slice : Slice := ⟨9316385505, 9319850322, 29828700142, 29840345152, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216552 := by decide +kernel

def plan : Schedule 9316385505 9319850322 29828700142 29840345152 :=
  .leaf slice bounds.1

end Direct300.S2563
