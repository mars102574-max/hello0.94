import Direct300.Schedule

namespace Direct300.S1331

def slice : Slice := ⟨4990360352, 4993930686, 15482048523, 15493693533, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223146 := by decide +kernel

def plan : Schedule 4990360352 4993930686 15482048523 15493693533 :=
  .leaf slice bounds.1

end Direct300.S1331
