import Direct300.Schedule

namespace Direct300.S1120

def slice : Slice := ⟨4234355453, 4237950596, 13025916481, 13037548450, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224697 := by decide +kernel

def plan : Schedule 4234355453 4237950596 13025916481 13037548450 :=
  .leaf slice bounds.1

end Direct300.S1120
