import Direct300.Schedule

namespace Direct300.S1121

def slice : Slice := ⟨4237950596, 4241545589, 13037548450, 13049180420, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224688 := by decide +kernel

def plan : Schedule 4237950596 4241545589 13037548450 13049180420 :=
  .leaf slice bounds.1

end Direct300.S1121
