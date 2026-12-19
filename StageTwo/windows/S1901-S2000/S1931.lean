import Direct300.Schedule

namespace Direct300.S1931

def slice : Slice := ⟨7113158038, 7116667690, 22469054180, 22480699190, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219354 := by decide +kernel

def plan : Schedule 7113158038 7116667690 22469054180 22480699190 :=
  .leaf slice bounds.1

end Direct300.S1931
