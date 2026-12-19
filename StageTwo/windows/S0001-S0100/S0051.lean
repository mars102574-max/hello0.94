import Direct300.Schedule

namespace Direct300.S0051

def slice : Slice := ⟨224728398, 228951198, 586305503, 598000938, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 263925 := by decide +kernel

def plan : Schedule 224728398 228951198 586305503 598000938 :=
  .leaf slice bounds.1

end Direct300.S0051
