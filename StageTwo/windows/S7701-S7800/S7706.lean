import Direct300.Schedule

namespace Direct300.S7706

def slice : Slice := ⟨26630460225, 26633760600, 89715448455, 89727092403, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206274 := by decide +kernel

def plan : Schedule 26630460225 26633760600 89715448455 89727092403 :=
  .leaf slice bounds.1

end Direct300.S7706
